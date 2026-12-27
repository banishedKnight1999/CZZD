// Exact Gaussian-integer inverse Cayley map and trace frame. GMP only.
#include <array>
#include <gmpxx.h>
#include <iostream>
#include <algorithm>
#include <stdexcept>
using namespace std;
using Z=mpz_class;
struct G{
    Z a,b;
    G(Z a=0,Z b=0):a(std::move(a)),b(std::move(b)){}
    G operator+(const G &x)const{return {a+x.a,b+x.b};}
    G operator-(const G &x)const{return {a-x.a,b-x.b};}
    G operator-()const{return {-a,-b};}
    G operator*(const G &x)const{return {a*x.a-b*x.b,a*x.b+b*x.a};}
    G mul(const Z& n)const{return {a*n,b*n};}
    G bar()const{return {a,-b};}
    Z norm()const{return a*a+b*b;}
    bool operator!=(const G&x)const{return a!=x.a||b!=x.b;}
    void out()const{cout<<a<<' '<<b<<' ';}
};
using M=array<array<G,8>,8>;
M adj(const M& m){
    M u;for(int i=0;i<8;++i)for(int j=0;j<8;++j)u[i][j]=m[j][i].bar();return u;
}
M mul(const M& x,const M& y){
    M u;for(int i=0;i<8;++i)for(int k=0;k<8;++k)for(int j=0;j<8;++j)
        u[i][j]=u[i][j]+x[i][k]*y[k][j];return u;
}
// Reverse differentiation of subset-minor recurrence computes all cofactors together.
G det(const M& m,M* ad=nullptr){
    G t[256],g[256]; t[0]=G(1);
    for(int s=1;s<256;++s){
        int i=__builtin_popcount(s)-1,sg=1;
        for(int j=7;j>=0;--j)if(s>>j&1){
            auto a=m[i][j]*t[s^(1<<j)];t[s]=sg>0?t[s]+a:t[s]-a;sg=-sg;
        }
    }
    if(ad){
        g[255]=G(1);
        for(int s=255;s>0;--s){
            int i=__builtin_popcount(s)-1,sg=1;
            for(int j=7;j>=0;--j)if(s>>j&1){
                int p=s^(1<<j);G v=sg>0?g[s]:-g[s];sg=-sg;
                (*ad)[j][i]=(*ad)[j][i]+v*t[p];
                g[p]=g[p]+v*m[i][j];
            }
        }
    }return t[255];
}
template<class A> void reduce(A& a){
    Z g=0;for(auto&v:a)g=gcd(g,v);if(g==0)throw runtime_error("zero frame");
    for(auto&v:a)v/=g;
}
template<class A> size_t width(const A&a){size_t l=0;for(auto& v:a)l=max(l,mpz_sizeinbase(v.get_mpz_t(),2));return l;}
void frame(const M& u){
    M obs[3];const auto ud=adj(u);
    array<Z,3> x{},z{},e{};
    for(int k=0;k<3;k++){
        M m;
        for(int i=0;i<8;i++)for(int j=0;j<8;j++){
            if(k==2)m[i][j]=(j<4?u[i][j]:-u[i][j]);
            else if(k==0)m[i][j]=u[i][j^4];
            else m[i][j]=u[i][j^4]*G(0,j<4?1:-1);
        }
        obs[k]=mul(m,ud);
        for(int i=0;i<4;++i){
            x[k]+=2*obs[k][i+4][i].a;
            z[k]+=obs[k][i][i].a-obs[k][i+4][i+4].a;
        }
    }
    for(int i=0;i<3;++i)e[i]=x[(i+1)%3]*z[(i+2)%3]-x[(i+2)%3]*z[(i+1)%3];
    if(e[1]==0)throw runtime_error("axis minor");
    array<Z,6> h{z[2],0,-z[0],2*x[2],0,-2*x[0]};
    reduce(e);reduce(h);int gap=int(width(e))-int(width(h));
    for(auto&v:e){v<<=max(0,-gap);cout<<v<<' ';}
    for(auto&v:h){v<<=max(0,gap);cout<<v<<' ';}
    array<Z,640> out;int pos=0;
    for(int b=0;b<2;b++)for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        G r[2][5];
        for(int k=0;k<3;k++){
            const M&m=obs[k];G a=m[i][j],c=m[i][j+4],d=m[i+4][j],q=m[i+4][j+4];
            G f[3]={b?d:a,b?q-a:c+d,b?-c:q};
            for(int l=0;l<3;l++){
                auto v=f[l].mul(e[k]),w=f[l].mul(h[k]);
                r[0][l]=r[0][l]+v;r[0][l+2]=r[0][l+2]+v;
                r[1][l]=r[1][l]+w;r[1][l+1]=r[1][l+1]+f[l].mul(h[k+3]);r[1][l+2]=r[1][l+2]-w;
            }
        }
        for(auto&row:r)for(auto&v:row){out[pos++]=v.a;out[pos++]=v.b;}
    }
    reduce(out);for(auto&v:out)cout<<v<<' ';
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);cin>>hex;cout<<hex;
    Z scale;M m;int sg[8],sign=1;
    cin>>scale;
    for(int& s:sg){cin>>s;s=s?1:-1;sign*=s;}
    for(auto&row:m)for(auto&v:row)if(!(cin>>v.a>>v.b))return 2;
    M mt=adj(m),X=mul(mt,m),ad;
    for(int i=0;i<8;i++)for(int j=0;j<8;j++)X[i][j]=X[i][j]+(mt[i][j]-m[i][j]).mul(scale);
    G z=det(X,&ad);Z D=z.norm();if(D<=0)return 3;
    M Y=mul(mul(m,ad),mt),U;
    for(int i=0;i<8;i++)for(int j=0;j<8;j++)U[i][j]=(Y[i][j].mul(2)-(i==j?z:G())).mul(sg[i])*(j<7?z.bar():z.mul(sign));
    const M gram=mul(adj(U),U);Z d2=D*D;
    for(int i=0;i<8;i++)for(int j=0;j<8;j++)if(gram[i][j]!=(i==j?G(d2):G()))return 4;
    if(det(U)!=G(d2*d2*d2*d2))return 5;
    cout<<D<<' ';Z div=D;
    for(auto&row:U)for(auto&v:row){v.out();div=gcd(div,v.a);div=gcd(div,v.b);}
    for(auto&row:U)for(auto&v:row){v.a/=div;v.b/=div;}
    frame(U);cout<<'\n';
}
