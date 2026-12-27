#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using I=int64_t;
int main(){
 const I N=500000000, cap=100000, size=cap+2;
 vector<I> f(size),hits(size),a(size);
 I P=0,deficit=0, at=0,lastneg=0; I d=1,lo=0,hi=0,A=0,L=0,E=0, count=0, last=0, maxgap=0;
 cout<<"n,a,peak,low,high,violations,last_violation,maxLow,maxHigh,P,L\n";
 I maxLow=0,maxHigh=0;
 for(I n=1;n<=N;n++){
    if(d<1 || d>cap) return 1;
    A+=d;
    a[n%size]=A;
    for(I j=n-1;j>=0 && A-a[j%size]<=cap;--j) ++hits[A-a[j%size]];
    E+=2*f[d]+1;
    I w=hits[d]- ++f[d];
    L+=w;
    if(n<=500){
        I brute=0;
        for(int i=0;i<n;i++)for(int j=i+2;j<=n;j++)brute+=a[j]-a[i]==d;
        if(w!=brute) return 4;
    }
    P+=max<I>(0,10*w-9*d);
    if(10*L<A)lastneg=n;
    if(A-10*L>deficit){deficit=A-10*L;at=n;}
    maxgap=max(maxgap,d);
    I x=max<I>(0,d-2*w), y=max<I>(0,10*w-7*d);
    if(x||y){last=n;++count;lo+=x;hi+=y;}
    if(x>maxLow||y>maxHigh) cerr<<n<<","<<d<<","<<w<<","<<x<<","<<y<<"\n";
    maxLow=max(maxLow,x);maxHigh=max(maxHigh,y);
    d=1+hits[d];
    if(2*(A+d)!=2+3*n+E+2*L) return 2;
    if((n&(n-1))==0 || n%10000000==0)
      cout<<n<<','<<A<<','<<maxgap<<','<<lo<<','<<hi<<','<<count<<','<<last<<','<<maxLow<<','<<maxHigh<<','<<P<<','<<L<<endl;
 }
  cerr<<"max(A-10L)="<<deficit<<" at "<<at<<"; last positive at "<<lastneg<<"; P="<<P<<endl;
}
