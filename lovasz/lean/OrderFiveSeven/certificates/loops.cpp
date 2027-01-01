// ll tablefile lo hi cnt : closed loops (letters b,c; no bb; points distinct)
#include <bits/stdc++.h>
using namespace std;int N;vector<vector<int>> ab;int R;int cnt;int x[64];
int S[64][4];
bool test(){for(int s=0;s<N;s++){int p=s;for(int i=0;i<R;i++)p=ab[x[i]][p];if(p!=s)return false;}
 vector<int> q;for(int i=0;i<R;i++){int p=0;for(int j=i;j<R;j++)p=ab[x[j]][p];q.push_back(p);}sort(q.begin(),q.end());return unique(q.begin(),q.end())==q.end();}
void rec(int i){if(!cnt)return;if(i==R){if(x[R-1]!=1)return;for(int k=0;k<4;k++)if(S[i][k]!=S[0][k])return;if(test()){for(int j=0;j<R;j++)putchar("bc"[x[j]]);putchar(' ');fflush(stdout);cnt--;}return;}
 for(int g=1;g>=0;g--){if(g==0&&i&&x[i-1]==0)continue;if(i==0&&g)continue;x[i]=g;for(int k=0;k<4;k++)S[i+1][k]=ab[g][S[i][k]];rec(i+1);}}
int main(int n,char**v){ifstream f(v[1]);f>>N;vector<int>t(3*N);for(int&y:t)f>>y;ab.assign(2,vector<int>(N));for(int i=0;i<N;i++)for(int g=0;g<2;g++)ab[g][i]=t[3*t[3*i]+1+g];
 cnt=atoi(v[4]);S[0][0]=0;S[0][1]=1;S[0][2]=N/2;S[0][3]=N/3;for(R=atoi(v[2]);R<=atoi(v[3])&&cnt;R+=2)rec(0);puts("");}
