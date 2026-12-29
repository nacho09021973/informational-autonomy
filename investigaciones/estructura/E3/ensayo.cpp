// E3. Simulación del registro lógico. No se asigna la cinta física de historia.
// g++ -O3 -std=c++17 -Wall -Wextra -pedantic ensayo.cpp -o /tmp/e3
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
using namespace std;

using Bits = uint32_t;
struct Interior { Bits tabla; int q; };
struct Mundo {
    string nombre;
    int n;
    array<int,8> a,b;
    int ir(int x,int u) const { return (u?b:a)[x]; }
    int color(int x) const { return (x%4)/2; }
};

const Mundo anillo{"C4",4,{1,2,3,0},{3,0,1,2}};
const Mundo completo{"K4",4,{1,2,3,0},{1,3,0,2}};
const Mundo doble{"C8",8,{1,2,3,4,5,6,7,0},{7,0,1,2,3,4,5,6}};

int salida(Bits t, int q) {return (t>>q)&1;}
int avanzar(Bits t,int q,int u) {return (t>>(4+2*(q+4*u)))&3;}
void mutar(Interior& z,int j) {
    if(j<20) z.tabla ^= 1u<<j;
    else z.q ^= j-20;
}
// Ésta es toda la función plástica. Se desconoce la posición real y la red.
bool paso(Interior& z,int bit,int u,int j) {
    bool choque = salida(z.tabla,z.q)!=bit;
    z.q=avanzar(z.tabla,z.q,u);
    if(choque) mutar(z,j);
    return choque;
}

// Auditor externo: saturación del producto finito, sin cota de palabras.
bool exacto(const Mundo& m, int x, Interior z) {
    unsigned vistos=0;
    int cola[32],fin=0;
    auto insertar = [&](int p,int q) {
        int i=p*4+q;
        if(!(vistos&(1u<<i))) { vistos |= 1u<<i; cola[fin++]=i; }
    };
    insertar(x,z.q);
    for(int i=0;i<fin;i++) {
        int p=cola[i]/4, q=cola[i]%4;
        if(m.color(p)!=salida(z.tabla,q)) return false;
        for(int u=0;u<2;u++) insertar(m.ir(p,u),avanzar(z.tabla,q,u));
    }
    return true;
}

// Segundo certificado, independiente del producto. Sólo para los dos mundos mínimos.
bool isomorfo(const Mundo& m,int x,Interior z) {
    int mapa[4]={-1,-1,-1,-1},p=x,q=z.q;
    for(int i=0;i<4;i++) {
        if(mapa[p]!=-1 || m.color(p)!=salida(z.tabla,q)) return false;
        mapa[p]=q;
        p=m.ir(p,0); q=avanzar(z.tabla,q,0);
    }
    unsigned usados=0;
    for(int i=0;i<4;i++) {
        usados |= 1u<<mapa[i];
        for(int u=0;u<2;u++)
            if(mapa[m.ir(i,u)]!=avanzar(z.tabla,mapa[i],u)) return false;
    }
    return usados==15;
}

struct Fuente {
    mt19937 gen;
    explicit Fuente(unsigned s):gen(s){}
    unsigned azar(unsigned n) {
        const unsigned limite = (0u-n)%n;
        unsigned r;
        do {r=gen();} while(r<limite);
        return r%n;
    }
};

int main() {
#ifdef NDEBUG
    return 2;
#endif
    // Barrido sin selección de semillas, presupuesto fijo.
    constexpr int plazo=1<<21, repeticiones=64;
    cout<<"mundo,semilla,pasos,choques,ultimo_choque,exacto,control,tabla,q,x,lesiones_fallidas\n";
    for(const Mundo& m:{anillo,completo}) {
        int buenos=0;
        for(Bits t=0;t<(1u<<20);t++) {
            bool ok=exacto(m,0,{t,0});
            assert(ok==isomorfo(m,0,{t,0}));
            buenos+=ok;
        }
        assert(buenos==6);
        for(int i=0;i<repeticiones;i++) {
            unsigned seed=41273+i;
            Fuente f(seed), testigo(seed+100000);
            Interior z{f.azar(1u<<20),int(f.azar(4))};
            Interior c{testigo.azar(1u<<20),int(testigo.azar(4))};
            int x=0, choques=0,ultimo=0;
            for(int t=1;t<=plazo;t++) {
                int u=f.azar(2), j=f.azar(24);
                c.q=avanzar(c.tabla,c.q,u);
                if(paso(z,m.color(x),u,j)) {
                    // Mismo calendario y mutaciones, sin retroacción del error propio.
                    mutar(c,j);
                    choques++; ultimo=t;
                }
                x=m.ir(x,u);
            }
            bool ok=exacto(m,x,z);
            assert(ok==isomorfo(m,x,z));
            assert(exacto(m,x,c)==isomorfo(m,x,c));
            int lesiones=0;
            if(ok) {
                for(int j=4;j<20;j++) {
                    Interior roto=z;
                    mutar(roto,j);
                    lesiones+=!exacto(m,x,roto);
                }
                assert(lesiones==16);
            }
            if(m.n==4 && m.nombre=="C4") {
                assert(exacto(doble,x,z)==ok);
                assert(exacto(doble,x+4,z)==ok);
            }
            cout<<m.nombre<<','<<seed<<','<<plazo<<','<<choques<<','<<ultimo<<','
                <<ok<<','<<exacto(m,x,c)<<','<<z.tabla<<','<<z.q<<','<<x<<','<<lesiones<<'\n';
        }
    }
}
