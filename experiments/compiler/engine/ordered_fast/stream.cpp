
// Specialized ball evaluation of degree-294 projection samples with FLINT Arb.
// Based on SU8_Closure/elimination/norm.cpp, basis and scaling unchanged.
#include <array>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <cstdlib>
#include <flint/arb.h>
#include <flint/fmpz.h>
slong bits;
struct Z {
   arb_t x;
   Z(int a=0){arb_init(x); arb_set_si(x,a);}
   Z(const Z&a){arb_init(x);arb_set(x,a.x);}
   Z(Z&&a){arb_init(x);arb_swap(x,a.x);}
   Z& operator=(const Z&a){arb_set(x,a.x);return *this;}
   Z& operator=(Z&&a){arb_swap(x,a.x);return *this;}
   ~Z(){arb_clear(x);}
   Z operator-()const{Z v;arb_neg(v.x,x);return v;}
   Z operator+(const Z&a)const{Z v;arb_add(v.x,x,a.x,bits);return v;}
   Z operator-(const Z&a)const{Z v;arb_sub(v.x,x,a.x,bits);return v;}
   Z operator*(const Z&a)const{Z v;arb_mul(v.x,x,a.x,bits);return v;}
   Z operator/(const Z&a)const{Z v;arb_div(v.x,x,a.x,bits);return v;}
   Z& operator+=(const Z&a){arb_add(x,x,a.x,bits);return *this;}
   bool operator!()const{return arb_contains_zero(x);}
   friend std::istream& operator>>(std::istream&in,Z&a){
       std::string s; if(in>>s){
           fmpz_t p; fmpz_init(p);
           if(fmpz_set_str(p,s.c_str(),16)) throw std::runtime_error("corrupt sample");
           arb_set_fmpz(a.x,p);arb_set_round(a.x,a.x,bits);fmpz_clear(p);
       }return in;
   }
   void export_interval()const{
       if(!arb_is_finite(x))throw std::runtime_error("nonfinite");
       fmpz_t a,b,e;fmpz_init(a);fmpz_init(b);fmpz_init(e);
       arb_get_interval_fmpz_2exp(a,b,e,x);
       char *s=fmpz_get_str(NULL,16,a), *t=fmpz_get_str(NULL,16,b), *u=fmpz_get_str(NULL,16,e);
       std::cout<<s<<" "<<t<<" "<<u<<"\n";flint_free(s);flint_free(t);flint_free(u);
       fmpz_clear(a);fmpz_clear(b);fmpz_clear(e);
   }
};
Z pw(const Z&a,unsigned n){Z v;arb_pow_ui(v.x,a.x,n,bits);return v;}
Z divex(const Z&a,const Z&b){return a/b;}
// T^3 = c0+c1*T+c2*T^2.
Z c0,c1,c2;
struct P {
    Z a,b,c;
    P(Z x=0,Z y=0,Z z=0):a(std::move(x)),b(std::move(y)),c(std::move(z)){}
    P operator+(const P&v)const{return {a+v.a,b+v.b,c+v.c};}
    P operator-(const P&v)const{return {a-v.a,b-v.b,c-v.c};}
    P operator-()const{return {-a,-b,-c};}
    P operator*(int t)const{return {a*t,b*t,c*t};}
    P operator*(const P&v)const{
        Z t4=c*v.c,t3=b*v.c+c*v.b+t4*c2;
        return {a*v.a+t3*c0,a*v.b+b*v.a+t4*c0+t3*c1,
                a*v.c+b*v.b+c*v.a+t4*c1+t3*c2};
    }
    P shift()const{return {c*c0,a+c*c1,b+c*c2};}
    Z norm()const{
        P d=shift(),e=d.shift();
        return a*(d.b*e.c-d.c*e.b)-b*(d.a*e.c-d.c*e.a)+c*(d.a*e.b-d.b*e.a);
    }
};
P Q;
struct R {
    P a,b;
    R(P x=P(),P y=P()):a(std::move(x)),b(std::move(y)){}
    R operator+(const R&v)const{return {a+v.a,b+v.b};}
    R operator-(const R&v)const{return {a-v.a,b-v.b};}
    R operator-()const{return {-a,-b};}
    R operator*(const R&v)const{return {a*v.a+Q*(b*v.b),a*v.b+b*v.a};}
};
template<class T> struct C {
    T r,i;
    C(T x=T(),T y=T()):r(std::move(x)),i(std::move(y)){}
    C operator+(const C&v)const{return {r+v.r,i+v.i};}
    C operator-(const C&v)const{return {r-v.r,i-v.i};}
    C operator*(const C&v)const{return {r*v.r-i*v.i,r*v.i+i*v.r};}
    T dot(const C&v)const{return r*v.r+i*v.i;}
    C adj()const{return {r,-i};}
    C unit(int m)const{
        if(m==1)return *this;
        if(m==-1)return {-r,-i};
        if(m==2)return {-i,r};
        return {i,-r};
    }
};
template<class T> using Mat=std::array<std::array<C<T>,4>,4>;
Z moment(const Mat<Z>& H){
    Z s=0;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        C<Z> u;
        for(int k=0;k<4;k++)u=u+H[i][k]*H[k][j];
        s+=H[i][j].dot(u);
    }
    return s;
}
R marker(const Mat<R>& X){
    constexpr int col[3][4]={{2,3,0,1},{2,3,0,1},{3,2,1,0}};
    constexpr int ph[3][4]={{-2,2,2,-2},{1,1,-1,-1},{2,2,-2,-2}};
    C<R> N[3][3];
    for(int j=0;j<3;++j)for(int x=0;x<2;++x)for(int y=2;y<4;++y){
        C<R> M;
        for(int r=0;r<4;r++)M=M+(X[r][x]*X[col[j][r]][y]).unit(ph[j][r]);
        for(int k=0;k<3;k++)if(col[k][x]==y){
            int a=ph[k][x];
            N[j][k]=N[j][k]+M.unit(std::abs(a)==2?-a:a);
        }
    }
    auto g=[&](int i,int j){
        R z;
        for(int k=0;k<3;k++)z=z+N[i][k].dot(N[j][k])-N[k][i].dot(N[k][j]);
        return z;
    };
    R a=g(0,0),b=g(0,1),c=g(0,2),d=g(1,1),e=g(1,2),h=g(2,2);
    return a*(d*h-e*e)-b*(b*h-e*c)+c*(b*e-c*d);
}
void node(Mat<Z> A,Mat<Z> B,Mat<Z> F,Mat<Z> G,int deg,Z n,Z ba){
    Z ell=moment(B);
    // The two columns have unequal spinor weights. For the comparison only,
    // use n^3 * moment(A) so the choice is independent of homogeneous scale.
    if(arb_gt(pw(moment(A)*pw(n,3),2).x,pw(ell,2).x)){
        std::swap(A,B);std::swap(F,G);ell=moment(B);
    }
    if(!ell){std::swap(A,B);std::swap(F,G);ell=moment(B);}
    if(!ell){std::cout<<"skip\n";return;}
    Mat<Z> pl,mi;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        pl[i][j]=A[i][j]+B[i][j]; mi[i][j]=A[i][j]-B[i][j];
    }
    Z b0=moment(A),xp=moment(pl),xm=moment(mi);
    Z b1=(xp-xm)/2-ell,b2=(xp+xm)/2-b0;
    Z gc=1;
    c0=-ell*ell*b0;c1=-ell*b1;c2=-b2;
    Mat<P> K,D;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)
        K[i][j]={{ell*F[i][j].r,G[i][j].r},{ell*F[i][j].i,G[i][j].i}};
    P s,s2;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        C<P> d;
        for(int k=0;k<4;k++)d=d+K[k][i].adj()*K[k][j];
        D[i][j]=d;
        if(i==j)s=s+d.r;
        s2=s2+d.dot(d);
    }
    Q=(s*s)*2-s2*4;
    Z den=1;
    if(deg<648){
        Z rq=divex(Q.norm(),pw(ell,8));
        Z rd=divex(((s*s-Q)*4).norm(),pw(ell,8));
        if(!rq || !rd){std::cout<<"skip\n";return;}
        den=pw(rq,deg==294?8:6)*rd*rd*pw(n,18);
    }
    Mat<R> L;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        C<P> w;
        for(int k=0;k<4;k++)w=w+K[i][k]*D[k][j];
        C<P> x=K[i][j];
        L[i][j]={{(s*x.r)*2-w.r*4,x.r},{(s*x.i)*2-w.i*4,x.i}};
    }
    R m=marker(L);
    P f=m.a*m.a-Q*(m.b*m.b);
    Z num=divex(f.norm(),pw(ell,144))*pw(gc,deg==294?32:deg==342?40:72)*ba;
    (num/den).export_interval();
}
#include "spin.inc"
// Transmit the two matrix polynomials once. All scalar samples use the same
// directed ball arithmetic and the common projective normalization.
int main(int argc,char **argv){
    if(argc!=2)return 2;
    bits=std::atoi(argv[1]);
    std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
    std::cin>>std::hex;std::cout<<std::hex;
    Square<8> U;for(auto&row:U)for(auto&z:row)std::cin>>z.r>>z.i;setup(U);
    Mat<Z> B[4][5];
    for(auto &b:B)for(auto&m:b)for(auto&row:m)for(auto&z:row)
        if(!(std::cin>>z.r>>z.i))return 3;
    Z u,v;
    while(std::cin>>u>>v){
        Z n=u*u+v*v,ba=spinor(u,v,n);Mat<Z>H[4];
        Z mon[]={pw(u,4),pw(u,3)*v,u*u*v*v,u*pw(v,3),pw(v,4)};
        for(int k=0;k<4;k++)for(int i=0;i<4;i++)for(int j=0;j<4;j++){
            G t;
            for(int l=0;l<5;l++)t=t+B[k][l][i][j]*G(mon[l]);
            if(k%2==0)t={t.r/n,t.i/n};
            H[k][i][j]=std::move(t);
        }
        node(H[0],H[1],H[2],H[3],294,n,ba);
    }
}
