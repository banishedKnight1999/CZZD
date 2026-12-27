/* Straight-line dyadic expression VM. A proposal in mode 0 has two tangents.
 * Mode 1/2 returns outward enclosures with 0/1 tangent. Mode 3 is unscaled
 * Gaussian integer preprocessing. Mode 4 returns two interval tangents. Every output slot is single-assignment. */
#include <gmpxx.h>
#include <cstdint>
#include <stdexcept>
#include <vector>
#include <sstream>
#include <string>
using I=mpz_class;
struct Op {int op,a,b;};
struct V { I p[6]; };
struct Kernel {
    int mode,n,prec;
    I S,t,u,v,d,g;
    std::vector<V> z;
    Kernel(int m,int n_,int prec_,int total):mode(m),n(n_),prec(prec_),S(I(1)<<prec),z(total){}
    static void down(I& r,const I&a,const I&b){mpz_fdiv_q(r.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());}
    static void up(I& r,const I&a,const I&b){mpz_cdiv_q(r.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());}
    void bounds(I&lo,I&hi,const I*x,const I*y){
        int sl=x[0]>=0?1:x[1]<=0?-1:0, sr=y[0]>=0?1:y[1]<=0?-1:0;
        if(sl==1){lo=x[sr==1?0:1]*y[0];hi=x[sr==-1?0:1]*y[1];}
        else if(sl==-1){lo=x[sr==-1?1:0]*y[1];hi=x[sr==1?1:0]*y[0];}
        else if(sr){lo=x[sr==1?0:1]*y[sr==1?1:0];hi=x[sr==1?1:0]*y[sr==1?1:0];}
        else{lo=x[0]*y[1];g=x[1]*y[0];if(g<lo)lo=g;hi=x[0]*y[0];g=x[1]*y[1];if(g>hi)hi=g;}
        lo>>=prec;mpz_cdiv_q_2exp(hi.get_mpz_t(),hi.get_mpz_t(),prec);
    }
    void divbounds(I&lo,I&hi,const I* x,const I* y) {
        if (y[0]<=0 && y[1]>=0) throw std::runtime_error("denominator");
        bool first=true;
        for(int i=0;i<2;i++) for(int j=0;j<2;j++){
            I g1=x[i]<<prec,g2;
            down(g2,g1,y[j]);if(first||g2<lo)lo=g2;
            up(g2,g1,y[j]);if(first||g2>hi)hi=g2;
            first=false;
        }
    }
    void eval(int count,const Op*code) {
        int dim=mode==0?3:mode==1?2:mode==2?4:mode==4?6:1;
        for(int j=0;j<count;++j){
            auto [op,a,b]=code[j];
            I *r=z[n+j].p,*x=z[a].p,*y=z[(op==1||op==2||op==3||op==5)?b:0].p;
            switch(op){
                case 1: for(int i=0;i<dim;i++)r[i]=x[i]+y[i]; break;
                case 2: for(int i=0;i<dim;i++)r[i]=x[i]-y[i]; break;
                case 3:
                   if(mode==0){
                       r[0]=(x[0]*y[0])>>prec;
                       for(int i=1;i<3;i++){r[i]=x[0]*y[i];mpz_addmul(r[i].get_mpz_t(),x[i].get_mpz_t(),y[0].get_mpz_t());r[i]>>=prec;}
                   }else if(mode==3){r[0]=x[0]*y[0];}
                   else{
                       bounds(r[0],r[1],x,y);
                       for(int i=2;i<dim;i+=2){bounds(r[i],r[i+1],x,y+i);bounds(t,u,x+i,y);r[i]+=t;r[i+1]+=u;}
                   }
                   break;
                case 4:
                   for(int i=0;i<dim;i++)r[i]=x[(mode==1||mode==2||mode==4)&&b<0?(i^1):i]*b;
                   break;
                case 5:
                   divbounds(r[0],r[1],x,y);
                   if(mode==2){I pair[2];bounds(pair[0],pair[1],r,y+2);t=x[2]-pair[1];u=x[3]-pair[0];pair[0]=t;pair[1]=u;divbounds(r[2],r[3],pair,y);}
                   break;
                case 6:
                   if(x[0]<=0)throw std::runtime_error("radicand");
                   t=x[0]<<prec; r[0]=sqrt(t);
                   if(mode==0){d=r[0]*2;for(int i=1;i<=2;i++){t=x[i]<<prec;down(r[i],t,d);}}
                   else if(mode==1 ||mode==4){
                      t=(x[1]<<prec)-1;r[1]=sqrt(t)+1;
                      if(mode==4){
                          I coeff[2],sq=S*S;
                          down(coeff[0],sq,2*r[1]);up(coeff[1],sq,2*r[0]);
                          for(int i=2;i<6;i+=2)bounds(r[i],r[i+1],x+i,coeff);
                      }
                   }
                   else throw std::runtime_error("unsupported sqrt");
                   break;
                default:throw std::runtime_error("op");
            }
        }
    }
};
static thread_local std::string result;
extern "C" const char *run(const Op*code,int count,int n,int mode,int prec,const char*inputs,const int*which,int out){
    try{
        Kernel k(mode,n,prec,n+count);
        int dim=mode==0?3:mode==1?2:mode==2?4:mode==4?6:1;
        std::istringstream in(inputs);in>>std::hex;
        for(int i=0;i<n;i++)for(int j=0;j<dim;j++)if(!(in>>k.z[i].p[j]))throw std::runtime_error("input");
        k.eval(count,code);
        result.clear();
        for(int i=0;i<out;++i)for(int j=0;j<dim;j++){result+=k.z[which[i]].p[j].get_str(16);result+=' ';}
    }catch(std::exception&e){result="!";result+=e.what();}
    return result.c_str();
}
extern "C" const char *iterate(const Op*code,int count,int n,int prec,const char*inputs,const int*which,int maxit,int exponent){
    try{
        Kernel k(0,n,prec,n+count);
        std::istringstream in(inputs);in>>std::hex;
        for(int i=0;i<n;i++)if(!(in>>k.z[i].p[0]))throw std::runtime_error("input");
        I &a=k.z[0].p[0],&b=k.z[1].p[0],s=k.S,rad=s>>exponent;
        k.z[0].p[1]=s;k.z[1].p[2]=s;
        I *x=k.z[which[0]].p,*y=k.z[which[1]].p,dt,dw,det,nd;
        for(int i=1;i<=maxit;++i){
            k.eval(count,code);
            det=x[1]*y[2]-x[2]*y[1];if(!det)throw std::runtime_error("singular");
            nd=(y[2]*x[0]-x[2]*y[0])<<prec;Kernel::down(dt,nd,det);
            nd=(x[1]*y[0]-y[1]*x[0])<<prec;Kernel::down(dw,nd,det);
            a-=dt;b-=dw;
            if(b<=rad || b>2*s||abs(a)>2*s)throw std::runtime_error("chart");
            if(abs(dt)<rad && abs(dw)<rad){
                result=a.get_str(16)+" "+b.get_str(16)+" "+std::to_string(i);
                return result.c_str();
            }
        }
        throw std::runtime_error("limit");
    }catch(std::exception&e){result="!";result+=e.what();}
    return result.c_str();
}
