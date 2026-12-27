// Evaluate the spinor determinant as homogeneous form of degree 32.
// Suppressing the common content of A*conj(A) rescales all samples together.
using G=C<Z>;
template<size_t N> using Square=std::array<std::array<G,N>,N>;
template<size_t N> G determinant(const Square<N>&a){
   std::array<G,1<<N> t;t[0].r=1;
   for(int mask=1;mask<(1<<N);mask++){
       int i=__builtin_popcount(mask)-1,m=1;
       for(int j=N-1;j>=0;j--) if(mask>>j&1){
           t[mask]=t[mask]+(a[i][j]*t[mask^(1<<j)]).unit(m);
           m=-m;
       }
   }
   return t.back();
}
G coeffspin(const Square<8>&U,int yp){
    Square<8> M;
    for(int h=0;h<2;h++){
        int u=h?-yp:1,v=h?1:yp;
        std::array<G,5> vals,c;
        for(int a=0;a<5;a++){
            Square<4>A;
            for(int i=0;i<4;i++)for(int j=0;j<4;j++)
                A[i][j]=(U[i][j]+U[i][j+4]*G(a))*G(u)+(U[i+4][j]+U[i+4][j+4]*G(a))*G(v);
            vals[a]=determinant(A);
        }
        int fac=1,base[6]={1};
        for(int k=0;k<5;k++){
            if(k)fac*=k;
            G a{vals[0].r/fac,vals[0].i/fac};
            for(int j=0;j<=k;j++)c[j]=c[j]+a*G(base[j]);
            for(int j=0;j<4-k;j++)vals[j]=vals[j+1]-vals[j];
            for(int j=k+1;j>0;j--)base[j]=base[j-1]-base[j]*k;base[0]*=-k;
        }
        for(int i=0;i<4;i++)for(int j=0;j<5;j++)M[i+4*h][i+j]=c[j];
    }
    return determinant(M);
}
std::array<G,33> spin;
void setup(const Square<8>&U){
    std::array<G,33> vals;
    for(int i=0;i<33;i++)vals[i]=coeffspin(U,i);
    Z fac=1,base[34]={1};
    for(int k=0;k<33;k++){
        if(k)fac=fac*k;
        G a{vals[0].r/fac,vals[0].i/fac};
        for(int j=0;j<=k;j++)spin[j]=spin[j]+a*G(base[j]);
        for(int j=0;j<32-k;j++)vals[j]=vals[j+1]-vals[j];
        for(int j=k+1;j>0;j--)base[j]=base[j-1]-base[j]*k;base[0]=base[0]*(-k);
    }
}
Z spinor(Z u,Z v,Z n){
    G t;Z h=1;
    for(int j=32;j>=0;j--){t=t*G(v)+spin[j]*G(h);h=h*u;}
    return t.dot(t)/pw(n,8);
}
