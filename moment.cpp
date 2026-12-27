#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using I=int64_t;
// Zero based g(i). Before the next iteration, the available prefix ends at g(i+1).
// One more online update gives g(i+2), with no inspection of future terms.
int main(){
 const I N=500000000, cap=100000, size=cap+2;
 vector<I> f(size),hits(size),a(size);
 I p=1,q=2,A=0,H=0,E=0,B=0,X=0,low=0,where=0,fail=0,last=0;
 a[1]=1; hits[1]=1;
 cout<<"n,A,E,peaks,H,small_ancestors,margin4\n";
 for(I n=1;n<=N;n++){
    if(p<1 || p>cap || q<1 || q>cap) return 1;
    if(q!=1+hits[p]) return 2;
    A+=p;
    if(a[n%size]!=A) return 3;
    a[(n+1)%size]=A+q;
    for(I j=n;j>=0 && A+q-a[j%size]<=cap;--j) ++hits[A+q-a[j%size]];
    I r=1+hits[q];
    if(n<=500){
        I brute=1;
        for(I i=0;i<=n;i++)for(I j=i+1;j<=n+1;j++)brute+=a[j]-a[i]==q;
        if(r!=brute) return 4;
    }
    H+=p*(2*f[p]+1); E+=2*f[p]+1; ++f[p];
    B+=max<I>(0,q-max(p,r));
    if(p<=1000) X+=r;
    I margin=4*(E-2*B)-A;
    if(margin<0){fail++;last=n;}
    if(margin<low){low=margin;where=n;}
    if((n&(n-1))==0 || n%10000000==0)
       cout<<n<<','<<A<<','<<E<<','<<B<<','<<H<<','<<X<<','<<margin<<endl;
    p=q;q=r;
 }
 cerr<<"minimum margin="<<low<<" at "<<where<<"; negative prefixes="<<fail<<"; last="<<last<<endl;
}
