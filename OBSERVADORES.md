# V-E a V-G · Memoria, simetría y fiabilidad

**Derivaciones candidatas.** El objeto es la estimación de un signo de plano a partir de las dos corrientes de [V-D](RECUPERACION.md). El objetivo fuerte es error $\le A e^{-aT^2}$ con $A,a>0$ uniformes. La regla no recibe el reloj, las entradas horizontales crudas ni el estado de otros canales. Se trabaja antes de envolver el toro, con $T+M<L$ suficiente para los segmentos verticales usados.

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

crece en el valor de la entrada, por $x+y=(x\oplus y)+2xy$. Hay cuatro estados por posición y canal. Bastan $\lceil\log_2(T+1)\rceil$ posiciones y tantos pasos adicionales sin entradas para vaciar los acarreos. El control de enteros en el código empaqueta los registros como bits paralelos. La arquitectura presupone un puerto y una lectura final del valor distribuido.

En un anillo cerrado homogéneo, con estados idénticos y entradas iguales por paso, la configuración diagonal permanece diagonal por inducción. Su capacidad accesible está acotada por $\log_2 d$ bits. Si recibe $M$ pares de corrientes contiguas, las dos historias anteriores sincronizan el anillo. Para $d$ fijo sus costes negativos logarítmicos son $O_{\varepsilon,d}((M+1)T)$. Esto ya impide el objetivo con $M=O(\log T)$ en ese contrato determinista.

## V-G. Monedas privadas

Supuestos adicionales: anillo cuya configuración inicial completa, incluidos los mensajes en tránsito, es invariante por rotación; $d$ cuenta los estados internos y el contenido de los canales, y no depende de $T$ ni de $M$; kernel local idéntico y fijo, monedas privadas independientes entre agentes y pasos condicionado al pasado y a las entradas, sin retroacción sobre la fuente de las corrientes. La respuesta se calcula de la configuración final.

En cada vista local elija un sucesor de máxima probabilidad con desempate fijo. Tiene probabilidad al menos $1/d$. La probabilidad condicional de seguir esa regla en todos los sitios durante $T$ pasos es al menos $d^{-MT}$ por la regla del producto. En las dos historias sincronizadas la regla modal se reduce a un autómata de $d$ estados. Elegidos $n,k$ para ese autómata, se llega a la misma configuración final. Combinando los costes,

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

**Pregunta pendiente.** ¿Qué obstrucción subsiste si una región abierta recibe entradas adicionales desde su frontera? Antes de generalizar, intentar refutar la construcción probabilística en el contrato cerrado.
