#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using I = int64_t;

// Enumerate every strict gap record using the exact prefix recurrence.
// The cap bounds requested differences only. Larger distances cannot be queried
// without first tripping the explicit guard below.
int main() {
    constexpr int N = 1000000, cap = 8192;
    vector<I> a{0}, freq(cap+1), hits(cap+1);
    I p = 0, g = 1, peak = 0;
    cout << "n,record,input,frequency,productRatio\n";
    for (int n=1; n<=N; ++n) {
        if (g < 1 || g > cap) return 2;
        if (n>1 && g>peak) {
            cout << n << ',' << g << ',' << p << ',' << freq[p] << ','
                 << double(p*freq[p])/(g*g) << endl;
            if (4*p*freq[p] < g*g) return 3;
        }
        if (n>1 && g+p<=peak) return 4;
        if (g>peak+1) return 5;
        peak=max(peak,g);
        a.push_back(a.back()+g);
        ++freq[g];
        for (int i=n-1; i>=0 && a[n]-a[i]<=cap; --i) ++hits[a[n]-a[i]];
        p=g;
        g=1+hits[p];
    }
    assert(a[N]==963307123 && peak==1813);
}
