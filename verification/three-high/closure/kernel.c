#include <stdint.h>
#include <stdlib.h>
#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API
#endif
typedef uint64_t U;
#define F(i) (UINT64_C(1)<<(i))
typedef struct {U g[64];int n;const char *s;int err;} graph;
static int vertex(graph *b){if(b->n>=64){b->err=1;return 0;}return b->n++;}
static void add(graph *b,int x,int y){if(x==y || b->g[x]&F(y)){b->err=1;return;}b->g[x]|=F(y);b->g[y]|=F(x);}
static int readterm(graph *b){
 char c=*b->s++;
 if(c>='a' && c<='c')return c-'a';
 int r=vertex(b);
 if(c=='*'){int x=readterm(b), y=readterm(b);add(b,r,x);add(b,r,y);}
 else if(c=='['||c=='{'||c=='('){
   int prev=c=='('?vertex(b):(c=='['?r:-1);if(c=='(')add(b,r,prev);
   while(*b->s && *b->s!=']' && *b->s!='}' && *b->s!=')'){
    int t=prev<0?r:vertex(b);
    if(prev>=0)add(b,prev,t);
    add(b,t,readterm(b)); prev=t;
   }
   if(!*b->s){b->err=1;return r;}
   b->s++;
   if(c=='['||c=='(')add(b,r,prev);
 }else b->err=1;
 return r;
}
static int extend(const U*g,int root,int cur,U seen,int extra,int odd){
 if(odd && extra>=4 && (g[cur]&F(root)))return 1;
 U rest=g[cur]&~seen&(~(F(root)-1));
 while(rest){
  int i=__builtin_ctzll(rest);rest&=rest-1;
  if(extend(g,root,i,seen|F(i),extra+__builtin_popcountll(seen&g[i])-1,1-odd))return 1;
 }
 return 0;
}
API int forbid(const char*src,int mask){
 graph b={.n=3,.s=src};
 if(mask&1)add(&b,0,1);
 if(mask&2)add(&b,1,2);
 if(mask&4)add(&b,2,0);
 if(mask&8){ // u,v share a 2-path
   int r=vertex(&b);add(&b,0,r); add(&b,r,1);}
 if(mask&16){ // also odd 3-path
   int r=vertex(&b), w=vertex(&b);add(&b,0,r);add(&b,r,w);add(&b,w,1);}
 if(mask&32){ // triangle segment, even path of length 4 with 1 extra, odd 3 with no extra
   int x=vertex(&b),y=vertex(&b),z=vertex(&b);
   add(&b,0,x);add(&b,1,y);add(&b,x,y);add(&b,x,z);add(&b,z,y);}
 for(int t=0;t<4;t++)if(mask&(64<<t)){
 int h=t/2;
 int x=vertex(&b);add(&b,h,x);
 if(t%2==0) add(&b,x,2);else{int y=vertex(&b);add(&b,x,y);add(&b,y,2);}
 }
 while(*b.s){
  int x=readterm(&b);
  if(*b.s=='-'){b.s++;int y=readterm(&b);add(&b,x,y);}
  if(b.err)return -1;
 }
 for(int i=0;i<3;i++)if(extend(b.g,i,i,F(i),-1,1))return 1;
 return 0;
}
