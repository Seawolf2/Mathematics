// Finite field evaluation of a rational fixed point sum. Input from flags.py.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <map>
#include <cstdlib>
using namespace std;
#ifndef PRIME
#define PRIME 100000007
#endif
constexpr int P=PRIME,K=34,MAXWT=8000000;
using ll=long long;
int mod(ll x){int y=x%P; return y<0?y+P:y;}
int mul(int x,int y){return mod(ll(x)*y);}
int invs[MAXWT+1];
int inv(int x){assert(x!=0 && abs(x)<=MAXWT);return x>0?invs[x]:P-invs[-x];}
struct Poly {
    int a[K]={1}; int n=0;
    void times(int x){
        assert(n+1<K);
        for(int j=++n;j>0;--j)a[j]=mod(a[j]+ll(x)*a[j-1]);
    }
    void divide(int x,int lim){
        for(int j=1;j<=lim;++j)a[j]=mod(a[j]-ll(x)*a[j-1]);
        n=lim;
    }
};
struct Block {int h=0,n=0,ids[2]={};};
using Weights=array<int,4>;
int m,r,dim;
struct Flag {
    int n,d,coeff;
    Block b[4];
    Poly c;
    void read(Weights w){
        cin>>n; assert(n<=4);
        coeff=1; d=n;
        for(int i=0;i<n;++i){
            cin>>b[i].h>>b[i].n;
            for(int j=0;j<b[i].n;++j){
                int x; cin>>x;
                int k=find(w.begin(),w.end(),x)-w.begin();
                assert(k<r); b[i].ids[j]=k;
            }
        }
        coeff=inv(b[0].h);
        for(int k:{0,1}){
            int len; cin>>len; d+=len;
            for(int i=0;i<len;++i){int x; cin>>x;coeff=mul(coeff,inv(x)); if(!k)c.times(x);}
        }
        assert(d<=dim);
    }
};
struct Piece { int mask,coef; };
struct Cell { int x[4],y[4],n=0,mask=0; };
struct PairSum {
    int w[16];
    Cell cells[4][4];
    const Flag *f,*g;
    // Interleave the distances on two opposite sides of a pivot.
    void merge(int i,int j,int a,int b,bool flip,int last,int mask,int coeff,Piece *out,int &n){
        const Flag &A=flip?*g:*f,&B=flip?*f:*g;
        if(a<0 && b==B.n){out[n++]={mask,coeff};return;}
        if(a>=0){
            int h=A.b[i].h-A.b[a].h,mm=mask;
            for(int c=j+1;c<b;++c)mm|=flip?cells[c][a].mask:cells[a][c].mask;
            merge(i,j,a-1,b,flip,h,mm,mul(coeff,inv(h-last)),out,n);
        }
        if(b<B.n){
            int h=B.b[b].h-B.b[j].h;
            merge(i,j,a,b+1,flip,h,mask,mul(coeff,inv(h-last)),out,n);
        }
    }
    int compute(const Flag &A,const Flag &B){
        f=&A;g=&B;
        int d=A.d+B.d;
        Poly z=A.c;
        // Convolution, then divide by the common Chern denominator.
        z.n=A.c.n+B.c.n;
        for(int k=z.n;k>=0;--k){
            ll x=0;
            for(int l=max(0,k-B.c.n);l<=min(A.c.n,k);++l)x+=ll(A.c.a[l])*B.c.a[k-l];
            z.a[k]=mod(x);
        }
        for(int l=0;l<r*r;++l) z.divide(w[l],d);
        for(int i=0;i<A.n;++i)for(int j=0;j<B.n;++j){
            auto &c=cells[i][j]; c.n=c.mask=0;
            for(int a=0;a<A.b[i].n;++a)for(int b=0;b<B.b[j].n;++b){
                int k=A.b[i].ids[a]*r+B.b[j].ids[b];
                c.x[c.n]=k;c.mask|=1<<k;
                c.y[c.n++]=A.b[i].ids[A.b[i].n-1-a]*r+B.b[j].ids[B.b[j].n-1-b];
            }
        }
        ll ans=0;
        for(int i=0;i<A.n;++i)for(int j=0;j<B.n;++j){
            Cell &c=cells[i][j]; if(!c.n)continue;
            int pre=0;
            for(int a=0;a<=i;++a)for(int b=0;b<=j;++b)if(a<i||b<j)pre|=cells[a][b].mask;
            Piece L[24],R[24];int l=0,k=0;
            merge(i,j,i-1,j+1,false,0,0,1,L,l);
            merge(j,i,j-1,i+1,true,0,0,1,R,k);
            for(int a=0;a<l;++a)for(int b=0;b<k;++b){
                int mask=pre|L[a].mask|R[b].mask;
                int after=(1<<(r*r))-1-mask-c.mask;
                int factor=mul(L[a].coef,R[b].coef);
                if(__builtin_popcount(mask)%2)factor=-factor;
                for(int t=after;t;t&=t-1)factor=mul(factor,w[__builtin_ctz(t)]);
                Poly q;
                for(int t=mask;t;t&=t-1)q.times(w[__builtin_ctz(t)]);
                for(int h=0;h<c.n;++h){
                    int e=d-r*r+1+q.n;
                    if(e>=0){
                        ll val=0;
                        for(int t=0;t<=min(q.n,e);++t)val+=ll(q.a[t])*z.a[e-t];
                        int x=mul(mod(val),factor);
                        for(int t=h+1;t<c.n;++t)x=mul(x,w[c.x[t]]);
                        ans+=x;
                    }
                    q.times(w[c.y[h]]); factor=-factor;
                }
            }
        }
        return mul(mul(A.coeff,B.coeff),mod(ans));
    }
};
int main(){
    ios::sync_with_stdio(false);
    if(!(cin>>m>>r))return 1;
    assert(m<=4 && r>=1 && r<=m && P<=200000033);
    dim=2*m*r-r*r-r*(r-1)/2;
    invs[1]=1;
    for(int i=2;i<=MAXWT;++i)invs[i]=P-mul(P/i,invs[P%i]);
    map<Weights,vector<Flag>> sides[2];
    for(auto &s:sides){
        int n; cin>>n;
        while(n--){
            Weights w={};
            for(int i=0;i<r;++i)cin>>w[i];
            Flag F;F.read(w);s[w].push_back(F);
        }
    }
    assert(cin);
    ll ret=0,pairs=0;
    for(auto &[x,ea]:sides[0])for(auto &[y,eb]:sides[1]){
        PairSum op;
        for(int i=0;i<r;++i)for(int j=0;j<r;++j)op.w[i*r+j]=x[i]+y[j];
        for(auto &a:ea)for(auto &b:eb){ret+=op.compute(a,b);++pairs;}
    }
    cout<<m<<" "<<r<<" "<<P<<" "<<mod(ret)<<" "<<pairs<<"\n";
}
