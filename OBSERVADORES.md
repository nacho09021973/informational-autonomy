# V-E a V-G · Memoria, simetría y fiabilidad

**Derivaciones candidatas.** El objeto es la estimación de un signo de plano a partir de las dos corrientes de [V-D](RECUPERACION.md). El objetivo fuerte es error $\le A e^{-aT^2}$ con $A,a>0$ uniformes. El signo es equiprobable y $0<\varepsilon<1/2$ es fijo. El lector empieza en un estado determinista independiente del signo y de los datos. Su regla es invariante en el tiempo y no recibe el reloj, las entradas horizontales crudas ni el estado de otros canales. Se trabaja antes de envolver el toro, con $T+M<L$ suficiente para los segmentos verticales usados.

## V-E. Observador determinista de K estados

Las emisiones $A=(1,0)$ y $B=(0,1)$ inducen dos transformaciones de un conjunto de $K$ estados. Sea $n$ el menor par al menos $K$. Desde el estado inicial, la órbita de A ha entrado en su ciclo al paso $n$. Llámese $p$ su periodo. Desde ese estado común la órbita de B tiene periodo $q$ después de $K$ pasos. Ambos periodos son a lo sumo $K$. Elija

$$
P=2\operatorname{mcm}(p,q),\qquad k=K+((T-n-K)\bmod P).
$$

Para $T\ge n+K+2K^2$ se cumple $k<K+2K^2$ y $T-k-n$ es un múltiplo positivo de $P$. En consecuencia,

$$
W_+=A^{T-k}B^k,\qquad W_-=A^nB^{T-n}
$$

terminan en el mismo estado. Toda decisión basada en ese estado falla en al menos un mundo. Una decisión final aleatoria común a ambos tiene suma de errores condicionados igual a uno.

### Realización en el cono de corrientes

El argumento también sirve para $M$ sensores verticales contiguos. Su cono usa a lo sumo $T+M-1$ filas en la misma columna de un plano. Si en cada paso todos los $f_j$ necesarios tienen el mismo signo, las diferencias se mantienen en cero dentro del cono decreciente. Las dos corrientes son entonces exactamente A o B.

Una palabra horizontal que alterna $+,-$ durante $a$ pasos pares y sigue con signos negativos tiene último récord positivo hasta $a$ y negativo después. Las cotas de probabilidad requieren eventos más amplios que una sola palabra.

* Mundo positivo. Durante la primera fase se necesita A en todo el cono. Durante los últimos $k$ pasos quedan a lo sumo $M+k-1$ filas relevantes. En ellas se impone la palabra completa con $a=T-k$, de probabilidad al menos $\varepsilon^T$ por fila. En las demás basta que el paseo no sea nunca negativo. Su probabilidad es al menos $b=1-\varepsilon/(1-\varepsilon)>0$, por la probabilidad de ruina del paseo sesgado desde cero con barrera en $-1$.
* Mundo negativo. En cada fila se exige el prefijo alternante de longitud $n$ y un primer negativo posterior. Desde la nueva altura $-1$ basta que el paseo no vuelva a cero, lo que ocurre con probabilidad al menos $b$. La probabilidad por fila es al menos $\varepsilon^{n+1}b$.

Usamos independencia de las filas, no de las historias temporales. Para $M=1$ ambas probabilidades condicionales son al menos $\exp[-C_\varepsilon K^2 T]$. Con signos equiprobables,

$$
P_{\rm err}\ge \tfrac12\exp[-C_\varepsilon K^2 T].
$$

Para alcanzar el objetivo hace falta $K=\Omega(\sqrt T)$. Si el horizonte no alcanza $n+K+2K^2$, esa restricción de tamaño ya implica la misma cota para $T$ grande. Junto con el acumulador, la memoria en bits es de orden $\log T$, es decir $\log\log L$ cuando $T$ es de orden $\sqrt{\ln L}$. La afirmación es sobre este flujo y este objetivo de error.

## V-F. Dos arquitecturas

Una máquina de $M$ componentes de $d$ estados que recibe un solo par de corrientes tiene a lo sumo $d^M$ estados. Para $d$ fijo necesita $\Omega(\log T)$ componentes por V-E. Con un extremo distinguido, dos cadenas de contadores binarios logran ese orden con lectura distribuida. Por canal, cada posición suma un bit almacenado y un acarreo entrante. El bit nuevo es su XOR y el acarreo al vecino superior es su AND. En la posición cero entra el bit de corriente de ese paso. En ausencia de desbordamiento,

$$
V=\sum_i 2^i(b_i+c_i)
$$

crece en el valor de la entrada, por $x+y=(x\oplus y)+2xy$. Hay cuatro estados por posición y canal. Bastan $\lceil\log_2(T+1)\rceil$ posiciones. La lectura global de bits y acarreos da $V$ exactamente en $T$. Vaciar los acarreos con ceros sólo sirve para obtener la representación binaria ordinaria si se permiten pasos adicionales. El control de enteros en el código empaqueta los registros como bits paralelos. La arquitectura presupone un puerto y una lectura final del valor distribuido.

En un anillo cerrado homogéneo, con estados idénticos y entradas iguales por paso, la configuración diagonal permanece diagonal por inducción. Su capacidad accesible está acotada por $\log_2 d$ bits. Si recibe $M$ pares de corrientes contiguas, las dos historias anteriores sincronizan el anillo. Para $d$ fijo sus costes negativos logarítmicos son $O_{\varepsilon,d}((M+1)T)$. Esto ya impide el objetivo con $M=O(\log T)$ en ese contrato determinista.

## V-G. Monedas privadas

Supuestos adicionales: anillo cuya configuración inicial completa, incluidos los mensajes en tránsito, es invariante por rotación; $d$ cuenta los estados internos y el contenido de los canales, y no depende de $T$ ni de $M$; kernel local idéntico y fijo, monedas privadas independientes entre agentes y pasos condicionado al pasado y a las entradas, sin retroacción sobre la fuente de las corrientes. La respuesta se calcula de la configuración final.

En cada vista local elija un sucesor de máxima probabilidad con desempate fijo que sólo depende de esa vista, sin usar la identidad del agente. Tiene probabilidad al menos $1/d$. La probabilidad condicional de seguir esa regla en todos los sitios durante $T$ pasos es al menos $d^{-MT}$ por la regla del producto. En las dos historias sincronizadas la regla modal se reduce a un autómata de $d$ estados. Elegidos $n,k$ para ese autómata, se llega a la misma configuración final. Combinando los costes,

$$
P_{\rm err}\ge \tfrac12 e^{-C_{\varepsilon,d}(M+1)T}d^{-MT}
\ge e^{-C'_{\varepsilon,d}(M+1)T}.
$$

Por tanto el objetivo cuadrático exigiría $M=\Omega(T)$. Es una condición necesaria. No se ha construido un anillo que alcance esa escala. No es una comparación a igualdad de topología, puertos y número de sensores con el contador anterior.

**La simetría inicial es necesaria.** Si un único enlace contiene un mensaje al empezar, el agente que lo recibe queda marcado y actúa como origen del contador de V-F. La regla sigue siendo local, idéntica y determinista, con $d$ constante. Bastan $M=\lceil\log_2(T+1)\rceil$ agentes para contar ambas corrientes sin error. Si se admite V-D, se alcanza el objetivo cuadrático con $M=O(\log T)$. No contradice la cota, porque la configuración inicial no es invariante por rotación.

### Extensión por clases funcionales

Sea una partición de los agentes en $Q$ clases, uniforme en el estado inicial completo, mensajes incluidos, y preservada por el mapa modal ante entradas comunes. El autómata cociente tiene como máximo $K=d^Q$ estados. La candidata es

$$
-\ln P_{\rm err}\le C_{\varepsilon,d}\,T(M+d^{2Q}).
$$

Para $T\ge n+K+2K^2$ se aplica el argumento por historias. Para $T$ menor, como $n\le K+1$, se tiene $T<n+K+2K^2\le 2K+1+2K^2\le5K^2$, luego $K^2>T/5$. El cono contiene $T(T+M-1)$ datos, e invertirlos todos cambia la verosimilitud como máximo en un factor $[(1-\varepsilon)/\varepsilon]^{T(T+M-1)}$. Por tanto $P_{\rm err}\ge\tfrac12[\varepsilon/(1-\varepsilon)]^{T(T+M-1)}$, y la misma forma de la cota vale con otra constante. Se mantiene $T+M<L$.

Si $M=o(T)$, el objetivo exige $Q\ge(\ln T)/(2\ln d)-O(1)$. Si se admite V-D, el anillo con un mensaje inicial alcanza ese orden con $Q=M=\lceil\log_2(T+1)\rceil$. No se afirma que la constante sea óptima.

$Q$ no cuenta tipos iniciales de agente ni roles observados a posteriori. Ese anillo empieza con dos tipos, pero su partición preservada más gruesa tiene $M$ clases. Las órbitas de simetría y la equivalencia de vistas sirven si respetan estados iniciales, reglas y desempates. Un grafo abierto, monedas comunes o una fuente que reacciona al lector requieren nuevas demostraciones.

### Las cotas con la fuente simplificada

Las cotas de V-E a V-G valen también si el lector recibe el signo $g_i(t)=f_{i+t}(t)$ de la [versión simplificada](RECUPERACION.md), en lugar de las dos corrientes. Se identifican A con $+$ y B con $-$, y se conservan $n$, $k$ y $P$. Las palabras $+^{T-k}-^k$ y $+^n-^{T-n}$ vuelven a terminar en el mismo estado.

Sean $M$ sensores en filas contiguas de una misma columna. Entre todos observan $T+M-1$ filas. La fila de posición relativa $r$ se observa en los pasos de $\max(1,r-M+1)$ a $\min(r,T)$, siempre con la misma palabra horizontal.

* Mundo positivo. Sólo las $M+k-1$ filas con $r>T-k$ necesitan la palabra completa con $a=T-k$, de probabilidad al menos $\varepsilon^T$ por fila. En las demás basta que el paseo no sea nunca negativo, con probabilidad al menos $b$.
* Mundo negativo. Sólo las filas con $r\le M+n-1$ necesitan el prefijo alternante de longitud $n$ y el posterior mantenimiento negativo, con probabilidad al menos $\varepsilon^{n+1}b$ por fila. En las demás basta que el paseo no sea nunca positivo, con probabilidad al menos $b$.

Ambos costes negativos logarítmicos son $O_\varepsilon((M+K^2)T)$ en el régimen $T\ge n+K+2K^2$. El coste de las monedas en V-G no cambia, y tampoco el número de datos usado en los horizontes cortos. Se mantienen por tanto $K=\Omega(\sqrt T)$, $M=\Omega(T)$ en el anillo simétrico y el umbral para $Q$. El contador con puerto y el anillo con un mensaje inicial funcionan contando por separado los signos $+$ y $-$ de un sensor.

La cota exige del orden de $\sqrt T$ estados y el contador usa un número polinómico en $T$. No se ha determinado el orden óptimo.

### Las cotas con la regla 184 y memoria

**Derivación candidata.** En la [variante con la regla 184](RECUPERACION.md) observamos exclusivamente el bit de memoria tras cada actualización y desplazamiento. Suponemos $2T<L$ y $T+M<L$. Los sensores leen simultáneamente filas contiguas de una misma columna y plano. Quedan fuera el bit de tráfico, los sensores dispersos y la aleatoriedad común. Se necesitan dos sucesos por fila.

1. **Signo constante favorable.** Bajo signo positivo exigimos sumas parciales no negativas de los incrementos $2x_i-1$ al recorrer cada mitad del cono desde el centro hacia fuera. Los primeros incrementos ya fuerzan $x_0=x_1=1$. No reiniciamos las sumas tras esos incrementos. Por independencia y ruina del paseo sesgado, la probabilidad es al menos $c_\varepsilon=(1-\varepsilon/(1-\varepsilon))^2$. Entonces $H(-u)\le0\le H(u)$ para todo $1\le u\le T$. Por la comparación de máximos de Recuperación, el primer paso escribe 1 y ningún paso posterior escribe 0. Por simetría se obtiene la historia negativa bajo signo negativo.
2. **Cambio en un instante prescrito.** Para $3\le a<T$ imponemos en las posiciones $1-T,\ldots,T$ la palabra $0^{T-1}1^{a-1}0^{T-a+2}$. Su probabilidad bajo cualquiera de los signos es al menos $\varepsilon^{2T}$. El bloque de $b=a-1$ unos empieza en la posición 0. En la prolongación por ceros, el vehículo de posición inicial $i$ empieza a moverse en la actualización $b-i$ y avanza en todas las siguientes, por inducción desde el extremo derecho. Así, antes de actualizar, el par en 0 y 1 es 11 en tiempos $0,\ldots,b-2$, luego 10, luego 01 y finalmente 00 desde el tiempo $b+1$. La memoria emite exactamente $+^a-^{T-a}$. La prolongación es válida porque hasta el paso $T$ sólo intervienen los $2T$ bits impuestos.

Tomamos $n$ como el menor par al menos $\max(K,4)$ y mantenemos $P,k$ de V-E. Si $T\ge n+K+2K^2$, la colisión sigue valiendo y ambos cortes $T-k,n$ son admisibles. En el mundo positivo imponemos el segundo suceso con $a=T-k$ en las $M+k-1$ filas de índice relativo $r>T-k$. En el negativo lo imponemos con $a=n$ en las $M+n-1$ filas con $r\le M+n-1$. En cada mundo basta el primer suceso en las demás filas. Imponer la historia completa garantiza compatibilidad entre sensores que leen la misma fila en tiempos distintos.

Con $N=T+M-1$ y $h$ igual al número de filas forzadas en cada mundo, la probabilidad condicional de la historia común es al menos $c_\varepsilon^{N-h}\varepsilon^{2Th}$. Como $h=O(M+K^2)$, el coste es $O_\varepsilon(T(M+K^2))$. En horizontes cortos $T<n+K+2K^2\le7K^2$ y el argumento de verosimilitudes se aplica a un máximo de $2TN$ bits iniciales.

Se obtiene $K=\Omega(\sqrt T)$ para un lector determinista de una sola emisión por paso. El contador con puerto alcanza el orden $\Theta(\log T)$ en componentes de tamaño fijo. En V-G el coste adicional de seguir el mapa modal sigue acotado por $MT\ln d$. Con $K=d^Q$ resulta

$$
-\ln P_{\rm err}\le C_{\varepsilon,d} T(M+d^{2Q}).
$$

Para $d\ge2$ fijo se mantienen la necesidad de $M=\Omega(T)$ bajo simetría rotacional completa y la de $Q\ge(\ln T)/(2\ln d)-O(1)$ si $M=o(T)$.

Aquí $K$ cuenta los estados del lector completo. Con $M$ sensores la necesidad general es $M+K^2=\Omega(T)$. En la cota para $Q$, el término acotado puede depender de $\varepsilon,d,A,a$. Si $2T<L$ pero $T+M\ge L$, entonces $M\ge L-T>T$. En ese régimen la conclusión lineal ya se cumple sin aplicar el argumento de filas distintas.

## Teorema candidato para emisiones de filas independientes

Esta formulación cubre los récords desplazados y la regla 184 con memoria. Las corrientes acopladas originales requieren su propio argumento. La revisión de Claude sobre c85512a es anterior a este enunciado.

### Fuente y observación

Sea $S$ un signo equiprobable. Para $T\ge5$ y $M\ge1$ tomamos $N=T+M-1$ filas distintas. Cada fila $r$ genera una palabra binaria $Y_r(1),\ldots,Y_r(T)$ con símbolos $+,-$. En el paso $t$, el sensor $j=0,\ldots,M-1$ recibe exclusivamente $Y_{j+t}(t)$. La fuente no recibe información del lector. Las constantes siguientes son uniformes en fila, horizonte y número de sensores.

1. Condicionado a $S$, las palabras de filas distintas son independientes. Dentro de una fila se permite dependencia temporal arbitraria.
2. Para cada signo $s$, la palabra constante $s^T$ tiene probabilidad al menos $c>0$ bajo $S=s$.
3. Para cada corte par $4\le a<T$, la palabra $+^a-^{T-a}$ tiene probabilidad al menos $e^{-bT}$ bajo cada uno de los dos signos, con $b>0$.
4. Sólo para la construcción superior, suponemos $P(Y_r(t)\ne s\mid S=s)\le B e^{-\lambda t}$ con $B\ge1$ y $\lambda>0$.

### Obstrucción bajo 1–3

Sea un lector determinista, con estado inicial fijo independiente de la fuente, transición invariante en el tiempo y decisión basada en el estado final. Basta que bajo entradas comunes a todos los sensores su evolución se reduzca a una máquina de a lo sumo $K$ estados que determine la decisión. Entonces, para alguna constante $C$ que sólo depende de $b,c$,

$$
-\ln P_{\rm err}\le C T(M+K^2).
$$

**Demostración.** Sea $n$ el menor par al menos $\max(K,4)$. Si $T\ge n+K+2K^2$, aplicamos la colisión de V-E a las dos entradas unánimes. Los cortes $a_+=T-k$ y $a_-=n$ son pares, al menos cuatro y menores que $T$. Ambas historias terminan en el mismo estado.

Bajo $S=+$ imponemos el cambio en $a_+$ a las filas $r>a_+$ y el signo constante favorable al resto. Bajo $S=-$ imponemos el cambio en $n$ a las filas $r\le M+n-1$ y el signo constante favorable al resto. La fila $r$ sólo se lee entre $\max(1,r-M+1)$ y $\min(r,T)$. Por tanto cada sensor recibe la historia prescrita, incluso cuando varios comparten una fila.

En cada mundo hay $h$ filas con cambio, respectivamente $M+k-1$ y $M+n-1$. El suceso cuesta a lo sumo $(N-h)\ln(1/c)+bTh$ en logaritmo negativo. Como $k<K+2K^2$ y $n\le K+3$, ambos costes son $O_{b,c}(T(M+K^2))$. El error medio es al menos la mitad de la menor probabilidad de los dos sucesos, incluso con una decisión final aleatoria que sólo dependa del estado.

Si $5\le T<n+K+2K^2$, imponemos en todas las filas la palabra con corte 4 bajo ambos signos. El lector recibe exactamente la misma entrada y $P_{\rm err}\ge e^{-bTN}/2$. Como $T<7K^2$, se obtiene la misma cota. Para $T<5$ las hipótesis no garantizan solapamiento.

### Monedas privadas y clases

Bajo el contrato cerrado de V-G, cada sitio tiene a lo sumo $d$ resultados locales completos, incluidos mensajes. El estado inicial es determinista. Las actualizaciones son independientes entre sitios condicionado al pasado y a la entrada, con monedas privadas nuevas en cada paso. Se elige el modo con desempate local fijo. Si la partición inicial en $Q$ clases se conserva ante entradas comunes por ese mapa, la configuración modal se determina por a lo sumo $d^Q$ estados conjuntos. Condicionada a cada historia de la fuente, la trayectoria modal tiene probabilidad al menos $d^{-MT}$. Aplicando el argumento anterior a las dos trayectorias,

$$
-\ln P_{\rm err}\le C T(M+d^{2Q}) + MT\ln d.
$$

Para error $\le A e^{-\alpha T^2}$ con $A,\alpha>0$ fijos se necesita $M+K^2=\Omega(T)$ en el caso determinista. Con $d\ge2$ fijo se necesita $M=\Omega(T)$ en el anillo inicialmente simétrico ($Q=1$), y $Q\ge(\ln T)/(2\ln d)-O(1)$ si $M=o(T)$. El término acotado depende de $b,c,d,A,\alpha$. No se afirma que la dependencia en $K$ sea óptima.

### Recuperación bajo 1 y 4

Para un único sensor los $T$ signos proceden de filas distintas. La mayoría falla, incluyendo empates, sólo si hay al menos $m=\lceil T/2\rceil$ errores. Cada conjunto de $m$ instantes tiene suma de índices al menos $m(m+1)/2$. Por independencia condicional y unión,

$$
P_{\rm err}\le \binom{T}{m}B^m e^{-\lambda m(m+1)/2}
\le (2B)^T e^{-\lambda T^2/8}.
$$

El acumulador usa $O(\log T)$ bits. Bajo las cuatro hipótesis, con un sensor, la cota inferior $K=\Omega(\sqrt T)$ da $\Omega(\log T)$ bits. Con un puerto distinguido y lectura global final, V-F alcanza así el orden óptimo en componentes de tamaño fijo suficiente. La suficiencia para un anillo completamente simétrico sigue abierta.

### Aplicaciones

En los récords desplazados, la palabra alternante de longitud par $a$ seguida de negativos cuesta a lo sumo $T\ln(1/\varepsilon)$ en logaritmo negativo bajo ambos signos. En la regla 184 el bloque anterior da $2T\ln(1/\varepsilon)$. Las historias constantes se justifican en las secciones respectivas y las tasas individuales en [Recuperación](RECUPERACION.md). Se mantienen las restricciones geométricas de cada modelo.

**Pregunta pendiente.** ¿Qué obstrucción subsiste si una región abierta recibe entradas adicionales desde su frontera? Antes de generalizar, intentar refutar la construcción probabilística en el contrato cerrado.
