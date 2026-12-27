struct J {
    Z a,b,c;
    J(Z x=0,Z y=0,Z z=0):a(x),b(y),c(z){}
    J operator+(const J&v)const{return {a+v.a,b+v.b,c+v.c};}
    J operator-(const J&v)const{return {a-v.a,b-v.b,c-v.c};}
    J operator-()const{return {-a,-b,-c};}
    J operator*(const J&v)const{return {a*v.a,b*v.a+a*v.b,c*v.a+a*v.c};}
    J operator*(int v)const{return {a*v,b*v,c*v};}
    J sqrt()const{ Z m;arb_sqrt(m.x,a.x,bits);return {m,b/(m*2),c/(m*2)};}
};
using FF=std::array<Mat<Z>,5>;
FF forms[4];
template<class T>Mat<T> evaluate(int k,T w){
    Mat<T> out;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        C<T> x;
        for(int l=4;l>=0;l--){
            auto u=forms[k][l][i][j];
            x={x.r*w+T(u.r),x.i*w+T(u.i)};
        }
        out[i][j]=x;
    }
    return out;
}
std::pair<J,J> equations(J t,J w){
    Mat<J> A= evaluate(0,w),B=evaluate(1,w),K=evaluate(2,w),G=evaluate(3,w),D,L;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        A[i][j]=A[i][j]+B[i][j]*C<J>(t);K[i][j]=K[i][j]+G[i][j]*C<J>(t);
    }
    J m,s,s2;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        C<J> h,d;
        for(int k=0;k<4;k++){
            h=h+A[i][k]*A[k][j];
            d=d+K[k][i].adj()*K[k][j];
        }
        m=m+A[i][j].dot(h);D[i][j]=d;
        if(i==j)s=s+d.r;s2=s2+d.dot(d);
    }
    J q=(s*s)*2-s2*4,r=q.sqrt();
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        C<J> x;
        for(int k=0;k<4;k++)x=x+K[i][k]*D[k][j];
        L[i][j]=K[i][j]*C<J>(s*2+r)-x*C<J>(J(4));
    }
    return {m,marker<J>(L)};
}
Z mid(const Z&z){Z m;arb_get_mid_arb(m.x,z.x);return m;}
Z load(bool inv){
    Z a,h,n,b;std::cin>>a>>h>>n;
    arb_add_error(a.x,h.x);return inv?n/a:a/n;
}
int main(int argc,char **argv) {
    bits=std::atoi(argv[1]);
    for(auto&f:forms)for(auto&m:f)for(auto&r:m)for(auto&v:r)std::cin>>v.r>>v.i;
    int p,q; std::cin>>p>>q;
    Z t=load(p),w=load(q);
    for(int i=0;i<8;i++){
        auto [a,b]=equations(J(t,1,0),J(w,0,1));
        Z det=a.b*b.c-a.c*b.b;
        if(!det){std::cerr<<"noninvertible\n";return 1;}
        Z t0=mid(t),w0=mid(w);
        auto [m,n]=equations(J(t0),J(w0));
        Z u=t0-(m.a*b.c-n.a*a.c)/det;
        Z v=w0-(n.a*a.b-m.a*b.b)/det;
        if(!arb_intersection(t.x,t.x,u.x,bits) || !arb_intersection(w.x,w.x,v.x,bits))return 2;
        std::cerr<<"refined "<<arb_rel_accuracy_bits(t.x)<<" "<<arb_rel_accuracy_bits(w.x)<<"\n";
        if(arb_rel_accuracy_bits(w.x)>bits-2200)break;
    }
    node(evaluate(0,w),evaluate(1,w),evaluate(2,w),evaluate(3,w),t);
}
