// Exact Gaussian-integer 8 x 8 determinant, using the verifier's subset recurrence.
// Input contains 128 signed hexadecimal components. Buffers reject overflow.
#include <gmp.h>
#include <cstring>
struct G {
    mpz_t x,y;
    G(){mpz_init(x);mpz_init(y);}
    ~G(){mpz_clear(x);mpz_clear(y);}
};
extern "C" int det8(const char **data, char *r, char *s, size_t n){
    G a[64], minors[256];
    for(int i=0;i<64;i++){
        if(mpz_set_str(a[i].x, data[i*2],16)||mpz_set_str(a[i].y,data[i*2+1],16))return -1;
    }
    mpz_set_ui(minors[0].x,1);
    for(unsigned m=1;m<256;m++){
        const int i=__builtin_popcount(m)-1;
        auto &z=minors[m];
        bool positive=true;
        for(unsigned b=m;b!=0;positive=!positive){
            int j=31-__builtin_clz(b);
            b^=1u<<j;
            auto &u=a[8*i+j],&v=minors[m^(1u<<j)];
            if(positive){
                mpz_addmul(z.x,u.x,v.x);mpz_submul(z.x,u.y,v.y);
                mpz_addmul(z.y,u.x,v.y);mpz_addmul(z.y,u.y,v.x);
            } else {
                mpz_submul(z.x,u.x,v.x);mpz_addmul(z.x,u.y,v.y);
                mpz_submul(z.y,u.x,v.y);mpz_submul(z.y,u.y,v.x);
            }
        }
    }
    auto &det=minors[255];
    if(mpz_sizeinbase(det.x,16)+2>n||mpz_sizeinbase(det.y,16)+2>n)return -2;
    mpz_get_str(r,16,det.x);mpz_get_str(s,16,det.y);
    return 0;
}
