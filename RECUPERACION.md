# V-B a V-D · Tiempo causal de recuperación

## V-B. Presupuesto de datos

Un pulso invierte cada copia física de $s_i$ con probabilidad fija $0<\varepsilon<1/2$, independientemente. No hay ruido posterior ni información lateral sobre los signos. Una sección longitudinal fija recibe una salida por plano tras $T$ pasos de radio $r$ en norma máxima. Se concede procesamiento global de esa sección sin coste. Para $2rT+1<L$ su pasado contiene a lo sumo $m=(2rT+1)^2$ copias por plano.

Entregando todas las copias del tubo al lector sólo aumenta su capacidad. El estimador óptimo por plano es la mayoría, con error $\delta_m=P(\mathrm{Bin}(m,\varepsilon)>m/2)$. El posterior de los signos factoriza. La media del valor absoluto de la esperanza condicional de la paridad es el producto de las correspondientes medias por signo. Así,

$$
P_{\rm acierto}\le [1+(1-2\delta_m)^L]/2.
$$

Para tiempo fijo el límite óptimo es $1/2$. El primer término de la cola, Stirling y el cociente geométrico acotado por $\varepsilon/(1-\varepsilon)$ dan $\delta_m=\Theta_\varepsilon(m^{-1/2}e^{-mD})$, con $D=-\frac12\ln[4\varepsilon(1-\varepsilon)]$. Ventaja constante exige $L\delta_m=O(1)$, luego

$$
T\ge \frac{1-o(1)}{2r}\sqrt{\ln L/D}.
$$

En dimensión espacial $d\ge2$ con la misma arquitectura se obtiene $\Omega((\ln L)^{1/(d-1)})$. Con acceso inicial a toda la red, en cambio, mayoría por plano y Hoeffding dan fallo a lo sumo $L\exp[-2L^2(1/2-\varepsilon)^2]$. El contrato de lectura es esencial.

## V-C. Un origen marcado por plano

### Récords unidimensionales

Para una palabra $x_1,\ldots,x_n$ de copias independientes de un signo, sea $H_j=\sum_{\ell=1}^j x_\ell$ con $H_0=0$. El estimador guarda el signo del último máximo o mínimo **estricto** que establece un récord. Hay al menos uno al primer paso.

En el canal positivo, cada signo positivo lanza una partícula hacia el origen y cada negativo deja una trampa inmóvil. Al encontrarse se borran ambos. La lectura se hace al llegar antes de aplicar la trampa de la posición de lectura. Tras procesar el prefijo, las trampas no emparejadas son $\max_{0\le i\le j}H_i-H_j$. Una partícula del siguiente sitio sólo llega si no queda ninguna trampa. El canal negativo invierte los signos. Esto implementa ambos récords con velocidad unitaria. Cada posición puede observar su propio prefijo a la vez.

Para signo positivo y $\mu=1-2\varepsilon$, basta que $H_j>0$ para $j>n/2$ y que $H_n>H_j$ para $0\le j\le n/2$. La primera condición excluye mínimos tardíos y la segunda garantiza un máximo tardío. Cada violación exige una suma de al menos $n/2$ variables de media $\mu$ no positiva. Por Hoeffding y unión, el fallo es como máximo $2(n+1)e^{-\mu^2n/4}\le Ae^{-an}$ para ciertas constantes positivas. El caso negativo es simétrico.

### Composición transversal

Con ejes transversales fila y columna, un frente parte del origen marcado y avanza una fila por paso por la columna cero. Al paso $j$ recoge el último récord horizontal de las columnas 1 a $j$ de la fila $j$. Allí crea una partícula y una trampa en canales verticales complementarios. La partícula viaja hacia el origen. Las trampas de filas anteriores ya existen cuando llega a ellas. Los arribos no cancelados al origen en $2j$ reproducen los récords de la palabra vertical. El lector absorbe las partículas. El frente necesita sólo una marca móvil. Se lee en $2n<L$.

Si hay $b<n/3$ errores horizontales, la altura final orientada es $n-2b>b$. Tras alcanzar un máximo por encima de $b$ no hay suficientes pasos desfavorables para alcanzar un nuevo mínimo. Por independencia entre filas y unión sobre los subconjuntos de $m=\lceil n/3\rceil$ errores,

$$
P_{\rm plano}\le 2^n\max(1,A)^n\exp[-am(m+1)/2]\le Ce^{-cn^2}.
$$

Por unión sobre $L$ planos, $T=2n=O(\sqrt{\ln L})$ basta incluso para fallo global $1/L$. Junto con V-B resulta optimalidad en orden bajo este contrato. No se restauran necesariamente todas las copias ni se reúne la paridad en un punto. La marca inicial es independiente del signo.

## V-D. Corrientes sin origen privilegiado

Cada sitio observa el último récord horizontal $f_j(t)$ de longitud $t$ en su fila. Fijada una columna, las filas son independientes. Para cada $\sigma=\pm1$ se inicia $C_j^\sigma(0)=0$ y al paso $t\ge1$ se toma

$$
u_j^\sigma(t)=\mathbf1[C_j^\sigma(t-1)-C_{j+1}^\sigma(t-1)<\sigma f_j(t)],
\quad C_j^\sigma(t)=C_j^\sigma(t-1)+u_j^\sigma(t).
$$

La diferencia $d_j=C_j-C_{j+1}$ se actualiza sumando $u_j-u_{j+1}$. En $1$ no aumenta y en $-2$ no disminuye. Los cuatro estados por canal bastan para generar las corrientes. El valor absoluto de cada contador exige integrar su corriente.

### Cota candidata para la lectura acumulada

Para signo positivo, tome $t_0=\lfloor T/8\rfloor$. Entre las $T$ filas del cono, marque las que den alguna estimación negativa en $t_0<t\le T$. Cada fila se marca con probabilidad a lo sumo $B e^{-aT/8}$ por suma geométrica. Sea $b$ el número marcado.

La regla para contadores enteros, con entrada $g=\sigma f$, equivale a

$$
C'_j=\min(C_j+1,\max(C_j,C_{j+1}+g_j)).
$$

Es monótona en ambos contadores y en la entrada. Para acotar por abajo el canal positivo, comience en cero en $t_0$, con $g=+1$ salvo en filas marcadas donde se fija $-1$. Para acotar por arriba el negativo, comience en $t_0$ uniforme con las entradas opuestas. En ambos entornos estáticos, tras $h$ pasos el aumento en $j$ es el máximo de las sumas de prefijos de longitud 0 a $h$ desde $j$. En efecto, extender el prefijo añade como máximo uno, y los prefijos no vacíos se descomponen en la primera entrada más un prefijo del vecino. Esto prueba la fórmula por inducción.

En consecuencia, $C_j^+(T)\ge T-t_0-2b$ y $C_j^-(T)\le t_0+b$. Para $b\le T/8$ gana el signo correcto. El fallo tiene probabilidad a lo sumo $2^T(Be^{-aT/8})^{\lfloor T/8\rfloor+1}$ para $T$ grande. Por unión sobre $L^3$ posiciones sobreviven el escalado $O(\sqrt{\ln L})$ y la elección posterior de la sección. Se supone $2T<L$ y se cuenta un empate como fallo.

El signo de $C_j^+-C_j^-$ se lee con $O(\log T)$ bits. Guardar sólo la última emisión exclusiva es otra regla, probada numéricamente. Los 711.808 registros del ensayo con sesgo positivo y ruido del 30 % comparten conos. No equivalen a observaciones independientes.

### Versión simplificada, sin contadores acoplados

La misma escala se obtiene sin $C^+$ ni $C^-$. Cada fila ejecuta la máquina de récords de V-C y, en cada paso, todo el estado local se desplaza además una fila en sentido transversal. La regla combinada es homogénea, determinista, de estados finitos y de radio 1 en norma máxima. No usa marcas ni fronteras.

Una celda fija situada en la fila $i$ observa en el paso $t$

$$
g_i(t)=f_{i+t}(t),
$$

es decir, el último récord de longitud $t$ de la fila $i+t$. El lector acumula $S_i(T)=\sum_{t=1}^{T}g_i(t)$ con $O(\log T)$ bits y responde con su signo. Un empate cuenta como fallo.

Para $T<L$ las filas $i+1,\ldots,i+T$ son distintas, luego $g_i(1),\ldots,g_i(T)$ son independientes. Por V-C, cada una es errónea con probabilidad a lo sumo $Ae^{-at}$. Un fallo exige al menos $m=\lceil T/2\rceil$ errores, y la suma de $m$ índices distintos es al menos $m(m+1)/2\ge T^2/8$. Por unión sobre los subconjuntos de $m$ índices,

$$
P_{\rm err}\le 2^T\max(1,A)^T e^{-aT^2/8}.
$$

La cota vale en cada posición. Por unión sobre las $L^3$ posiciones basta $T=O(\sqrt{\ln L})$, que es el orden óptimo según V-B. Las filas se usan una sola vez y no hace falta comparar dos corrientes.

Las cotas de V-E a V-G están formuladas para las corrientes de V-D. Su adaptación a esta fuente se describe en [Observadores](OBSERVADORES.md).

### Variante con la regla 184 y memoria

**Derivación candidata.** El modelo de dos cintas en anillos finitos se atribuye a Kari y Le Gloannec (2012) en la [versión publicada de Bušić, Fatès, Mairesse y Marcovici](https://doi.org/10.1214/EJP.v18-2325), §5.1, referencia 17. Su proposición 5.1 prueba la convergencia en la recta infinita. La [proposición 4 del preprint](https://arxiv.org/pdf/1111.4582) remite al trabajo de Le Gloannec de 2009. La tasa para la memoria y su aplicación transversal se deducen aquí.

En cada fila el primer bit $x_i$ sigue la regla 184. Si $x_i=1$ su nuevo valor es $x_{i+1}$, y si $x_i=0$ es $x_{i-1}$. El segundo bit, inicialmente cero, copia el valor común del par anterior $(x_{i-1},x_i)$ cuando ambos coinciden y se conserva en otro caso. Sólo este segundo bit se emite tras actualizar, con 1 interpretado como $+$ y 0 como $-$. Por traslación estudiamos el par $(x_0,x_1)$.

Sea $H(0)=0$ y $H(i)-H(i-1)=2x_i(0)-1$. Con $H_0=H$, la evolución

$$
H_{s+1}(i)=\max\{H_s(i-1),H_s(i+1)\}
$$

reproduce la regla 184 en las pendientes, como se comprueba en los ocho triples. Por inducción $H_s(i)$ es el máximo inicial a distancia a lo sumo $s$ de $i$ y de paridad $i+s$. En el paso $u$ la memoria toma el signo de $H_{u-1}(1)-H_{u-1}(-1)$ si es distinto de cero. Los dos máximos comparados comparten los índices interiores de $-u,-u+2,\ldots,u$ y sólo difieren en los extremos $u$ y $-u$.

Sean $R_t=\max_{0\le j\le t}H(j)$ y $L_t=\max_{-t\le j\le0}H(j)$. Si $R_t>L_t$, sea $j$ el primer índice positivo que alcanza $R_t$. En el paso $j$ gana estrictamente el extremo derecho. En cada paso posterior hasta $t$ el máximo derecho incluye $H(j)$ o $H(j-1)=R_t-1$ según la paridad. El extremo izquierdo vale a lo sumo $L_t\le R_t-1$, de modo que no puede sobrescribir la decisión. Por reflexión de las alturas, $L_t>R_t$ fuerza la salida negativa. No hace falta decidir los empates de máximos para esta cota.

Con signo positivo, un fallo implica $L_t\ge H(t)$. Para $\rho=2\sqrt{\varepsilon(1-\varepsilon)}<1$, Chernoff aplicado a los $t+k$ incrementos independientes entre $-k$ y $t$ da

$$
P_{\rm err}^{(1D)}(t)\le\sum_{k=0}^t P(H(t)-H(-k)\le0)
\le \frac{\rho^t}{1-\rho}.
$$

El signo negativo se trata por reflexión e intercambio de bits. Para $2T<L$ los $2t$ datos de cada fila son distintos. Al desplazar ambos registros una fila por paso como en la versión simplificada, el lector recibe estimaciones de filas independientes condicionado al signo. Con $A=(1-\rho)^{-1}$ y $D=-\ln\rho$, la misma unión sobre subconjuntos da $P_{\rm err}\le 2^T A^T e^{-DT^2/8}$. Se mantienen cuatro estados por celda, radio uno en norma máxima y $O(\log T)$ bits en el lector.

[Continuar con las cotas para observadores](OBSERVADORES.md).
