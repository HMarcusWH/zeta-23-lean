// Optional accelerator for Window_checks.py, identical to its --python recurrence.
// Input is a list of triples cos, sin, amplitude scaled by 2^46.
// Read input only from the companion script. No floating point arithmetic.
#include <cstdint>
#include <cstdio>
#include <cinttypes>
#include <cstdlib>
using i=std::int64_t;
using wide=__int128;
constexpr int N=16384, Q=5, T=65000;
constexpr i S= i{1}<<46;
alignas(64) static i c[N],s[N],a[N],b[N];
int main(){
    for(int j=0;j<N;++j){
        if(std::scanf("%" SCNd64 " %" SCNd64 " %" SCNd64,&c[j],&s[j],&a[j])!=3) return 1;
        if(c[j]<-S||c[j]>S||s[j]<-S||s[j]>S||a[j]<0||a[j]>S)return 2;
    }
    for(int k=1;k<=Q*T;++k){
        i X=0,Y=0;
        for(int j=0;j<N;++j){
            wide x=wide(c[j])*a[j]-wide(s[j])*b[j];
            wide y=wide(s[j])*a[j]+wide(c[j])*b[j];
            a[j]=static_cast<i>(x>>46);
            b[j]=static_cast<i>(y>>46);
            X+=a[j]; Y+=b[j];
        }
        if(k>=Q*100)std::printf("%" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 "\n",
             X-a[N-1],Y-b[N-1],a[N-1],b[N-1]);
    }
    return 0;
}
