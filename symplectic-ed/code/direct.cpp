// Second implementation of the localization sum. Same flag file format.
// Enumerate total orders of *distances* by permutations of two letters.
// Expand each individual term after cancelling its prefix, with no shared
// denominator, cell masks or polynomial convolutions.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
constexpr int prime=998244353, limit=8000000;
using Int=long long;
int mult(int a,int b){return Int(a)*b%prime;}
int table[limit+1];
int recip(int a){assert(a && abs(a)<=limit);return a>0?table[a]:-table[-a];}
struct Node { int val;vector<int> weight; };
struct Entry {
    vector<int> weights,ordinary;
    vector<Node> chain;
    int dim,den;
};
vector<Entry> read(int r){
    int n;cin>>n;
    vector<Entry> list(n);
    for(auto &e:list){
        e.weights.resize(r);
        for(auto &t:e.weights)cin>>t;
        int u;cin>>u;
        e.chain.resize(u);
        for(auto &b:e.chain){
            int s;cin>>b.val>>s;b.weight.resize(s);
            for(int &v:b.weight)cin>>v;
        }
        int a,b;cin>>a;e.ordinary.resize(a);
        e.den=recip(e.chain.front().val);
        for(int &v:e.ordinary){cin>>v;e.den=mult(e.den,recip(v));}
        cin>>b;
        for(int i=0;i<b;++i){int v;cin>>v;e.den=mult(e.den,recip(v));}
        e.dim=u+a+b;
    }
    return list;
}
struct Shuffle{int factor;int order[8]={};};
vector<Shuffle> arrangements(const vector<Node> &A,int i,const vector<Node> &B,int j){
    string s=string(i,'a')+string(B.size()-j-1,'b');
    vector<Shuffle> ans;
    do{
        Shuffle sh{};sh.factor=1;
        int h=0,u=i,v=j,n=0;
        for(char x:s){
            int next;
            if(x=='a'){
                --u;sh.order[u]=++n;
                next=A[i].val-A[u].val;
            }else{
                ++v;sh.order[4+v]=++n;
                next=B[v].val-B[j].val;
            }
            sh.factor=mult(sh.factor,recip(next-h));h=next;
        }
        ans.push_back(sh);
    }while(next_permutation(s.begin(),s.end()));
    return ans;
}
int contribution(const Entry &L,const Entry &R){
    const auto &A=L.chain,&B=R.chain;
    int d=L.dim+R.dim;
    int C[34]={1};int l=0;
    for(auto e:{&L,&R})for(int v:e->ordinary){
        for(int j=++l;j>=1;--j)C[j]=(C[j]+Int(v)*C[j-1])%prime;
    }
    vector<int> radical;
    auto inactive=[](const auto &chain,int w){
        for(auto &a:chain)for(int z:a.weight)if(z==w)return false;
        return true;
    };
    for(int x:L.weights)for(int y:R.weights)
        if(inactive(A,x)||inactive(B,y))radical.push_back(x+y);
    Int sum=0;
    int post[16],t[34];
    for(int i=0;i<(int)A.size();++i)for(int j=0;j<(int)B.size();++j){
        auto &X=A[i].weight,&Y=B[j].weight;
        if(X.empty()||Y.empty())continue;
        auto left=arrangements(A,i,B,j),right=arrangements(B,j,A,i);
        for(auto &a:left)for(auto &b:right){
            int k=0,sg=1;
            for(int w:radical)post[k++]=w;
            for(int u=0;u<(int)A.size();++u)for(int v=0;v<(int)B.size();++v){
                if(u==i&&v==j)continue;
                bool earlier=(u<=i&&v<=j);
                if(u<i&&v>j)earlier=a.order[u]>a.order[4+v];
                if(u>i&&v<j)earlier=b.order[v]>b.order[4+u];
                if(earlier){
                    if(A[u].weight.size()*B[v].weight.size()%2)sg=-sg;
                }else for(int x:A[u].weight)for(int y:B[v].weight)post[k++]=x+y;
            }
            int scale=mult(a.factor,b.factor)*sg;
            for(int h=0;h<k;++h)scale=mult(scale,post[h]);
            int size=X.size()*Y.size();
            // Use the opposite ordering inside this tied block.
            for(int h=size-1;h>=0;--h){
                int index=d-k-h;
                if(index>=0){
                    copy_n(C,index+1,t);
                    auto divide=[&](int w){
                        for(int z=1;z<=index;++z)t[z]=(t[z]-Int(w)*t[z-1])%prime;
                    };
                    for(int q=0;q<k;++q)divide(post[q]);
                    int coeff=(size-1-h)%2?-scale:scale;
                    for(int f=0;f<=h;++f){
                        int x=X[f/Y.size()]+Y[f%Y.size()];
                        int y=X[X.size()-1-f/Y.size()]+Y[Y.size()-1-f%Y.size()];
                        divide(y);
                        if(f<h)coeff=mult(coeff,x);
                    }
                    sum+=mult(coeff,t[index]);
                }
            }
        }
    }
    return mult(sum%prime,mult(L.den,R.den));
}
int main(){
    int m,r;cin>>m>>r;assert(m<=4 && r<=m && r>0);
    auto A=read(r),B=read(r);
    // The reciprocal table is required by read. It is initialized before main.
    assert(cin);
    Int s=0;for(auto &a:A)for(auto &b:B)s+=contribution(a,b);
    cout<<m<<" "<<r<<" "<<prime<<" "<<(s%prime+prime)%prime<<" "<<A.size()*B.size()<<"\n";
}
struct Init {
    Init(){table[1]=1;for(int i=2;i<=limit;++i)table[i]=prime-mult(prime/i,table[prime%i]);}
} init;
