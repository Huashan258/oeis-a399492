#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using I=int64_t;
int main(){
 const int cap=32768;
 vector<I> f(cap+1),hits(cap+1),a(1,0);
 I d=1,D=0,E=0,L=0, peak=0, at=0, last=0, Dpos=0, Dneg=0;
 cout<<"n,a,D,E,L,D_over_a,slack\n";
 for(I n=1;n<=10000000;n++){
    if(d<1 || d>cap) return 1;
    a.push_back(a.back()+d);
    for(int j=n-1;j>=0 && a[n]-a[j]<=cap;--j) ++hits[a[n]-a[j]];
    E+=2*f[d]+1;
    I w=hits[d]- ++f[d];
    L+=w;
    D+=abs(5*w-3*d);
    Dpos+=max<I>(0,5*w-3*d); Dneg+=max<I>(0,3*d-5*w);
    if(D!=Dpos+Dneg || Dpos-Dneg!=5*L-3*a[n]) return 3;
    I diff=5*D-2*a[n];
    if(diff>0) last=n;
    if((__int128)diff*at>(__int128)peak*n || at==0){peak=diff;at=n;}
    if(n<=500){
        I brute=0;
        for(int i=0;i<n;i++)for(int j=i+2;j<=n;j++)brute+=a[j]-a[i]==d;
        if(w!=brute) return 4;
    }
    d=1+hits[d];
    if(2*(a[n]+d)!=2+3*n+E+2*L) return 2;
    if((n&(n-1))==0 || n%1000000==0)
      cout<<n<<','<<a[n]<<','<<D<<','<<E<<','<<L<<','<<double(D)/a[n]<<','<<6*a[n]-13*D<<endl;
 }
 cerr<<"max (5D-2a)/n="<<peak<<"/"<<at<<", last positive n="<<last<<", pos="<<Dpos<<", neg="<<Dneg<<endl;
}
