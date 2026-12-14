/* Count solutions up to two. Input: one row-major 256-character argument.
   Each possible (cell, digit) covers four constraints. Lists of constraints
   and their candidate masks are related by link, bits and moves. */
#ifdef LEAN_MINIMAL_WIN64
int printf(const char*,...);
int puts(const char*);
char* strchr(const char*, int);
unsigned long long strlen(const char*);
#else
#include <stdio.h>
#include <string.h>
#endif
static unsigned long long nodes;
static int solutions;
static const char symbols[]="0123456789ABCDEF";
static int link[4096][4], bits[4096][4], moves[1024][16], av[1024];
static int covered[1024], trail[4096], top;
static char board[257];

static void init(void){
    for(int x=0;x<256;x++) for(int a=0;a<16;a++){
        int e=x*16+a, row=x/16, col=x%16;
        int keys[]={x,256+row*16+a,512+col*16+a,768+(row/4*4+col/4)*16+a};
        int slots[]={a,col,row,row%4*4+col%4};
        for(int t=0;t<4;t++){
            int k=keys[t], j=slots[t];
            link[e][t]=k;
            bits[e][t]=1<<j;
            moves[k][j]=e;
            av[k]=65535;
        }
    }
}
static void put(int e){
    board[e/16]=symbols[e%16];
    for(int t=0;t<4;t++){
        int k=link[e][t];
        covered[k]=1;
        while(av[k]){
            int f=moves[k][__builtin_ctz(av[k])];
            for(int j=0;j<4;j++) av[link[f][j]] &= ~bits[f][j];
            trail[top++]=f;
        }
    }
}
static void search(void){
    nodes++;
    int best=17,k=-1;
    for(int t=0;t<1024;t++) if(!covered[t]){
        int n=__builtin_popcount(av[t]);
        if(!n) return;
        if(n<best){best=n; k=t; if(n==1)break;}
    }
    if(k<0){solutions++;puts(board);return;}
    for(int u=av[k];u && solutions<2;u&=u-1){
        int e=moves[k][__builtin_ctz(u)], mark=top;
        put(e);
        search();
        while(top>mark){
            int f=trail[--top];
            for(int j=0;j<4;j++) av[link[f][j]]|=bits[f][j];
        }
        for(int t=0;t<4;t++) covered[link[e][t]]=0;
    }
}
int main(int argc,char**argv){
    if(argc!=2 || strlen(argv[1])!=256)return 2;
    init();
    for(int x=0;x<256;x++) if(argv[1][x]!='.'){
        const char *p=strchr(symbols,argv[1][x]);
        if(!p || !(av[x] & (1<<(p-symbols))))return 2;
        put(x*16+(int)(p-symbols));
    }
    search();
    printf("solutions (capped at 2) = %d, nodes = %llu\n",solutions,nodes);
    return solutions==1?0:1;
}
