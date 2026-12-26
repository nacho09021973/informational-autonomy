# De la coordinación a la memoria colectiva

## Punto de partida

El [informe de OpenAI sobre EIM-1](https://openai.com/index/surprising-agent-behavior-in-eim1/) motivó la pregunta sobre actividades colectivas ajenas a una tarea técnica. En §2.4 se describen 19 de 47 tareas largas con escritura colaborativa detectada alguna vez y otras 22 ejecuciones con instrucciones profesionales sin intercambios creativos o románticos sostenidos. Los criterios difieren. Estos datos no identifican una transición ni calibran los modelos que siguen.

Distinguimos generación, difusión y persistencia. Con $N$ agentes, $T$ pasos y probabilidad independiente $p$ por agente y paso, la probabilidad de al menos un inicio es $1-(1-p)^{NT}$. El mero crecimiento de episodios no demuestra retroacción.

### Mayoría de tres

Cada agente consulta tres mensajes uniformes con reemplazo y participa con probabilidad $p$ si al menos dos son favorables. Con muestreo independiente entre agentes, la cuenta siguiente es binomial de parámetros $N$ y $F(\rho)=p(3\rho^2-2\rho^3)$. A tiempo fijo, el límite de campo medio obedece a ese mapa. Además de cero aparecen

$$
\rho_\pm=\frac{3\pm\sqrt{9-8/p}}4,\qquad p_c=8/9,\quad \rho_c=3/4.
$$

Para $8/9<p<1$, $F'=6p\rho(1-\rho)$ da estabilidad de cero y de la rama superior, e inestabilidad de la inferior. A $p=0.96$ los umbrales son 0.5459 y 0.9541. En población finita la probabilidad condicional de extinción en un paso es al menos $(1-p)^N$. Por encima del umbral inestable, tomar primero tiempo infinito produce cero y tomar primero población infinita conduce a la rama superior. Queda abierta la escala del tiempo de extinción de este modelo.

### Coordinación y coste

Con $s_i\in\{0,1\}$, coste adicional $c$ y penalización por incompatibilidad $J$,

$$
U_i=-cs_i-\frac J{N-1}\sum_{j\ne i}|s_i-s_j|.
$$

La respuesta estricta es 1 si la fracción de los demás en 1 supera $(1+c/J)/2$. Para $0<c<J$ ambos consensos son equilibrios estrictos. Pasar todos de 1 a 0 mejora a todos. Cada mejora unilateral disminuye el potencial $H(k)=ck+Jk(N-k)/(N-1)$, con $k$ agentes en 1. Para $\sigma_i=2s_i-1$ es, salvo constante, el Ising de campo medio

$$
-\frac{J}{2(N-1)}\sum_{i<j}\sigma_i\sigma_j+\frac c2\sum_i\sigma_i.
$$

La barrera continua desde $N$ es $[JN-c(N-1)]^2/[4J(N-1)]$. Redondear el máximo al entero más cercano cambia la barrera en $O(1/N)$. El término dominante es $N(J-c)^2/(4J)$. El protocolo alternativo ya estaba disponible. Una actividad que se pueda eliminar unilateralmente con ahorro estricto y sin otra consecuencia favorable perdida no puede ser óptima. Sigue pendiente explicar la invención de una actividad.

## I–III. Relaciones, renovación y daño

Sea $S$ un signo justo. Tres parejas independientes condicionadas a $S$ tienen forma $(r_j,Sr_j)$ con $r_j$ justos. Se lee la mayoría de los tres productos y se regeneran las parejas con signos frescos. En ausencia de daño, $I(S_t;S_0)=1$ bit y $I(x_i(t+1);X_t)=0$. La inversión simultánea de ambos componentes de una pareja deja su producto intacto. Los 1.024 casos de inversión aparecen en la salida. Esta regla usa una lectura común.

## IV-A. Eliminación del lector común

En $\mathbb Z^2$ cada sitio contiene $a_z,b_z=\pm1$ y la relación es $q_z=a_zb_{z+e_x}$. Con $M_z$ igual a la mayoría de $q_z,q_{z+e_x},q_{z+e_y}$ y signos frescos independientes,

$$
a'_z=r_z,\qquad b'_z=r_{z-e_x}M_{z-e_x}.
$$

Entonces $q'_z=M_z$ y cada sitio nuevo es uniforme condicionado al pasado. Los vecinos comparten aleatoriedad. Invertir simultáneamente los dos factores de cualquier enlace conserva $q$. La mayoría norte-este-centro es la regla de Toom.

Si los errores iniciales están en $x\ge a,y\ge b,x+y\le c$, al paso siguiente la diagonal superior baja una unidad. Fuera de las otras dos fronteras no hay dos vecinos erróneos. Por inducción el borrado tarda como máximo $c-a-b+1$, o $2L-1$ en un cuadrado de lado $L$. Se supone exterior correcto y ausencia de nuevas averías.

## IV-B. Identidad no local

En un toro cúbico de lado $L\ge3$ orientamos los enlaces a lo largo de $x$ y aplicamos la mayoría dentro de cada plano transversal, en direcciones $y,w$. Usamos un índice $z=(i,j,k)$. Los planos limpios tienen $q_{i,j,k}=s_i$. Con signos independientes justos y máscaras uniformes, $S=\prod_i s_i$ es independiente de cualquier grupo de menos de $L$ celdas. Invertir los $a$ de un plano ausente cambia $S$ y deja intacta la observación.

Menos de $L$ celdas dañadas implican menos de $L$ relaciones dañadas por plano. Quedan al menos una fila y una columna limpias que permanecen limpias. Cortando por ellas se obtiene un cuadrado de lado $L-1$ y un tiempo de borrado de hasta $2L-3$. Una fila completa invertida persiste. El umbral para impedir la restauración exacta es $L$. Perder el bit lógico es otro criterio.

## IV-C. Transporte y lectura temporal

En los planos limpios $p'_{z+e_x}=q_zp_z$ implica $p_z(t+L)=Sp_z(t)$. Con polarizaciones iniciales independientes justas, un registro puntual hasta $T<L$ contiene cero bits sobre $S$. En $T=L$ contiene un bit. El operador de transporte complejo tiene frecuencias $2\pi n/L$ para signo positivo y $(2n+1)\pi/L$ para negativo, módulo $2\pi$. El cambio $p_i\mapsto g_i p_i$, $q_i\mapsto g_{i+1}q_i g_i$ preserva el transporte y su holonomía. No se presupone esa simetría en la reparación.

Para conservar la renovación individual puede añadirse $p_z=c_za_{z+e_y}$ con $c'_z=r_{z+e_y}q_{z-e_x}p_{z-e_x}$. El lector observa una pareja. Un daño transitorio puede corromper una vuelta incluso si después se repara.

## IV-D/E. Retroacción diseñada

En IV-D se acepta $M_z$ únicamente cuando $p_{z+e_y}=+1$. Con un defecto aislado el canal vecino está intacto. En el sector negativo la antiperiodicidad garantiza una activación en $L+1$ pasos como máximo. En el positivo el bloqueo tiene probabilidad $2^{-L}$ con preparación justa. Si una caja transversal de tamaño $h\times w$ tiene fronteras norte y este sanas comunes a todos los planos, el argumento por diagonales da $(h+w-1)(L+1)$ en el sector negativo.

IV-E admite $p=0$ inicialmente. Con $D_z=\mathbf1[q_z\ne M_z]$ se conserva la condición de activación y se sustituye el transporte por

$$
p'_{z+e_x}=q_z[(1-D_{z-e_y})p_z-D_{z-e_y}].
$$

Un desacuerdo emite hacia un canal vecino sano. El primer retorno tiene signo $-S$. Para $L$ par, un defecto por línea longitudinal con ambas coordenadas transversales pares permite $L^2/4$ daños sin interferencia. Reparación en $L+1$ para $S=-1$ y bloqueo para $S=+1$. En los controles se elige $i=(r(j+1)+k^2+jk)\bmod L$ para $r=0,1,2,3$. Algunas configuraciones pueden coincidir. La asimetría procede de la regla. La densidad de daños se anula y el criterio es la restauración de todas las relaciones.

## IV-F. Fijación simétrica y daño lógico

Cambiamos de modelo. Para $L$ impar, dos campos obedecen $p^\pm_{z+e_x}(t+1)=\pm q_z(t)p^\pm_z(t)$. Invertir todos los $q$ e intercambiar los campos invierte $S$. Cada sitio escoge uno de cuatro vecinos transversales al azar y copia con probabilidad $c_{uv}=c_{vu}$, igual a $3/4$ si ambos campos son positivos en el origen orientado del enlace y $1/4$ en otro caso. Las monedas son independientes condicionado al presente. Con preparación, daño y criterio simétricos, las probabilidades de supervivencia de los dos sectores coinciden por biyección de trayectorias.

La deriva de la magnetización de cada plano $m_i=L^{-2}\sum_{z\in i}q_z$ es cero por cancelación de $c_{uv}(q_v-q_u)$ entre sentidos. Los productos de magnetizaciones de planos distintos son martingalas por independencia condicional. En volumen finito una secuencia de copias a lo largo de un árbol, con retención de los demás sitios, tiene probabilidad uniformemente positiva para cada tamaño fijo. Los planos alcanzan consenso casi seguramente. Los campos pueden seguir evolucionando.

Con relaciones iniciales independientes justas, todos los momentos mixtos no vacíos de los signos finales se anulan. La ley final de signos es uniforme. Para $\Psi=\prod_i m_i$, la probabilidad condicional del signo global positivo es $(1+\Psi)/2$, con entropía binaria de ese parámetro. La fijación finita no prueba ruptura de simetría termodinámica.

Tras invertir $k_i$ relaciones por plano y relajar completamente,

$$
P_{\rm rec}=\tfrac12[1+\prod_i(1-2k_i/L^2)].
$$

Con daño independiente de probabilidad $\varepsilon$ resulta $[1+(1-2\varepsilon)^L]/2$. Cuando $\varepsilon L$ tiende a cero, a $\lambda$ finito o a infinito con $\varepsilon<1/2$, el límite es respectivamente $1$, $(1+e^{-2\lambda})/2$ o $1/2$. La escala del número de errores es $L^2$ para este canal.

## V. Selección espectral

Sea $\mathcal Pf(X)=\mathbb E[f(X')|X]$. Todo observable armónico que sólo dependa de $q$ se determina por su función terminal sobre el hipercubo de signos, por convergencia acotada. Los caracteres de Walsh terminales se extienden a $\prod_{i\in A}m_i$. Son independientes por restricción a consenso. La dimensión es $2^L$ con multiplicidades de grado $\binom Lk$. Queda sin clasificar el espacio completo que incluye los campos de transporte.

Un bit equilibrado independiente de todo subconjunto propio de signos justos debe cambiar al invertir cualquier coordenada. Sólo quedan las dos orientaciones de la paridad. La invisibilidad ante conjuntos de tamaño fijo es más débil.

Para una función booleana $F$ sin coeficientes de grado inferior a $k$, las martingalas y la perturbación independiente diagonalizan el canal terminal. Con $0<\varepsilon<1/2$,

$$
\mathbb E[F(s)F(s')]=\sum_A\widehat F(A)^2(1-2\varepsilon)^{|A|}
\le (1-2\varepsilon)^k.
$$

La última desigualdad usa Parseval. Es una limitación de esta relajación concreta. [El siguiente modelo](RECUPERACION.md) permite otras reglas de recuperación.
