// Numerical exploration only. Build with c++ -std=c++17 -O3 -ffp-contract=off.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <random>
#include <vector>
using namespace std;
constexpr int N=10;
using Row=array<double,N>;
using Mat=array<Row,N>;
mt19937_64 gen(17032026);
double uni(){return double(gen()>>11)*0x1p-53;}
void rotate_cols(Mat& q,int n,int i,int j,double angle){
  double c=cos(angle),s=sin(angle);
  for(int r=0;r<n;++r){
    double x=q[r][i],y=q[r][j];
    q[r][i]=c*x+s*y; q[r][j]=c*y-s*x;
  }
}
double invtrace(Mat a,int m){
  // Invert the lower Cholesky factor by forward substitution.
  double val=0;
  Mat b{};
  for(int i=0;i<m;++i){
    for(int j=0;j<=i;++j){
      double x=a[i][j];
      for(int r=0;r<j;++r) x-=a[i][r]*a[j][r];
      if(i==j && x<=1e-14) return 1e300;
      a[i][j]=(i==j?sqrt(x):x/a[j][j]);
    }
    for(int j=0;j<=i;++j){
      double x=(i==j);
      for(int r=j;r<i;++r) x-=a[i][r]*b[r][j];
      b[i][j]=x/a[i][i]; val+=b[i][j]*b[i][j];
    }
  }
  return val;
}
struct Problem {
  int n,k,m;
  Row mu;
  vector<array<int,N>> sub;
  double y;
  Problem(int n,int k,Row lam):n(n),k(k),m(n-k){
    double e[N+1]={1};
    for(int i=0;i<n;++i){
      mu[i]=1/lam[i];
      for(int j=i+1;j;--j) e[j]+=lam[i]*e[j-1];
    }
    y=(k+1)*e[k+1]/e[k];
    for(int s=0;s<(1<<n);++s){
      array<int,N> v{};int p=0;
      for(int i=0;i<n;++i) if((s>>i)&1) v[p++]=i;
      if(p==m)sub.push_back(v);
    }
  }
  double score(const Mat& q) const {
    Mat l{};
    for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
      for(int h=0;h<n;++h)l[i][j]+=q[h][i]*mu[h]*q[h][j];
    }
    double mn=1e300;
    for(const auto& v:sub){
      Mat a{};
      for(int i=0;i<m;++i)for(int j=0;j<=i;++j)a[i][j]=l[v[i]][v[j]];
      mn=min(mn,invtrace(a,m));
    }
    return mn;
  }
  double search() const {
    double best=0;
    for(int start=0;start<5;++start){
      Mat q{};
      for(int i=0;i<n;++i)q[i][i]=1;
      if(start) for(int b=0;b<3;++b) for(int i=0;i<n;++i) for(int j=0;j<i;++j)
        rotate_cols(q,n,i,j,6.283185307179586*uni());
      double f=score(q);
      for(double step=0.6;step>=1e-6;step*=0.5){
        for(int attempt=0;attempt<3*n*n;++attempt){
          int i=gen()%n, j=gen()%(n-1);
          if(j>=i)++j;
          Mat w=q;
          rotate_cols(w,n,i,j,step*(2*uni()-1));
          double g=score(w);
          if(g>f){q=w;f=g;}
        }
      }
      best=max(best,f);
    }
    return best;
  }
};
int main(){
  puts("n,k,profile,subsets,benchmark,best_seen,ratio_proxy");
  const char* names[]={"step","three","geometric","power","cluster","irregular","one"};
  for(int n=3;n<=9;++n)for(int k=1;k<n;++k)for(int f=0;f<7;++f){
    Row x{};
    for(int i=0;i<n;++i) switch(f){
      case 0:x[i]=i<k?1e4:1;break;
      case 1:x[i]=i<k-1?1e4:(i<=k?100:1);break;
      case 2:x[i]=pow(1e4,double(n-1-i)/(n-1));break;
      case 3:x[i]=pow(double(n)/(i+1),3);break;
      case 4:x[i]=i<k?1e4/(i+1):1+0.03*(n-i);break;
      case 5:x[i]=pow(1e4,uni());break;
      default:x[i]=i?1:1e4;
    }
    Problem p(n,k,x);
    double b=p.search();
    printf("%d,%d,%s,%zu,%.10g,%.10g,%.10g\n",n,k,names[f],p.sub.size(),p.y,b,p.y/b);
  }
}
