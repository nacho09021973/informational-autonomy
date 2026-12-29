<!-- Procedencia (escrita por ~/herramientas/revision/revision_ciega.sh @ 4a4fccaecc259da07956a30c50ea620f7e21ebd9; lo que sigue a la cabecera es la respuesta sin editar)
script sha256 0bd5b169c5a1662e022af9b3d1a8d816f1dae50a2c2b6a347aa3b19c89bb14e0; biblioteca sha256 af8f09a6b0e93f91a9b34ccbeba6ef48360e8cd5c6971616365fbd9c0528d51c
estado: COMPLETED; salida: 0; motivo de fin: cli_exit_0 (estado operativo, no validación del contenido)
modelo: claude-opus-5-6, esfuerzo: high, vía: claude -p sellado (2.1.358 (Claude Code))
opus.json sha256 0c611af22c076a410f24b2e77aa74f2fdeb1bccd4a609a6fdc532ec4ec18d41a
inicio: 2026-12-29T09:24:54Z  fin: 2026-12-29T09:26:27Z
documento: /home/ignac/informational-autonomy/revisiones/Q6/Q6.md ; último commit observado: sin versionar ; sha256 de la copia enviada afbda9bdfd97b88558fe1e5b21fd34d179dee1e9adfddd7087d4598152e9e2b2
documento: /home/ignac/informational-autonomy/revisiones/Q6/contexto_Q5.md ; último commit observado: sin versionar ; sha256 de la copia enviada c548bdeaa4ed8e1f0676f67b8826135b63486b2b80a6146022b5810f738784c9
entrada_opus.txt sha256 ff404d23c42ec1908fd8f2b43d3c2b4dd106d11d93e716962673323f4d4b77eb
respuesta sha256 f319f40f1c89c21f8e9c6e714d4b31355f2b5658b74306027829a289a92c9cab
-->

# Dictamen sobre Q6

**La prueba basta.** No encuentro ningún paso injustificado ni contraejemplo, y no queda ninguna obligación matemática pendiente. Solo hay precisiones expositivas. He comprobado todo a mano, sin ejecutar los scripts, y el dictamen no se apoya en ellos.

## Dictamen por paso

### 1. Motivación: correcta
- Con $a=1/2$, la segunda coordenada de $F$ es $1/3<1/2$, luego $F\not\ge aP$.
- El ejemplo es una permutación finita, no una regla de la cadena. El texto solo lo usa contra «promedios generales», así que no hay exceso.

### 2. Identidad (1): correcta
Con $D=a^2+(1-2a)u$, $Dh=a^2(1-u)$ y $b=a(u-a)$, los coeficientes de $D\cdot$(lado izquierdo) son:

| Término | Lado izquierdo por $D$ | Cuadrado |
|---|---|---|
| $I$ | $a^2(D-u+u^2)=a^2(u-a)^2$ | $b^2$ |
| $P$ | $a^2(1-u-D)=a^2(1-a)(1+a-2u)$ | $s^2-2bs$ |
| $M$ | $D(u-a^2)$ | $D(D+2b)$ |
| $PM+MP$ | $-sD$ | $-sD$ |

Las cuatro filas coinciden. El operador elevado al cuadrado es autoadjunto y $D>0$ en $[0,1]$, de donde sale la positividad.

### 3. Compresión (2) y cancelación (3): correctas
- Al comprimir por $E_u$ y tomar la traza se obtiene $u\,\tau(E_uM)+h(u)\tau(E_uP)-u\,h(u)\tau(E_u)-\tau(E_uK(M))\ge0$. La suma en $u$ da exactamente (2).
- Solo se usan ciclicidad y $\sum_uE_u=I$. No se supone que $F$ conmute con $M$ ni con $P$.
- $K(M)+K(I-M)=2sP+a^2I-2a^2(I-P)=2aP-a^2I$, con traza $2a^2-a^2=a^2$.

### 4. Idempotente simultáneo: correcto
- $S$ es compacto y no vacío. Por metrizabilidad, cada elemento es límite de potencias con tiempos que tienden a infinito.
- $S$ es semigrupo: $U^nB\in S$ para $n$ fijo, y después se pasa al límite por la izquierda con $B$ fijo.
- $EC$ es compacto porque $X\mapsto EX$ es débilmente continua, y es semigrupo porque $CEC\subset C$. De $EC=C$ se sigue que $\{X\in C:EX=E\}$ no es vacío. Por minimalidad es $C$, luego $E^2=E$.
- La simultaneidad es legítima: el argumento se aplica a $U_0\oplus U_1$, no a cada ley por separado.

### 5. Aproximantes y cálculo funcional: correctos
- $V^{t_j}f\rightharpoonup E_\theta^2P=f$. Como $\|V^{t_j}f\|=\|f\|$, la convergencia es fuerte.
- La extracción da $\|F_N-f\|_2^2=O(1/N)$. Cada $F_N$ es promedio de proyecciones locales, y por tanto una contracción positiva local.
- La fórmula de $\|h(A)-h(B)\|_2^2$ es exacta para $h$ real, y $\tau(E^A_uE^B_v)=\tau(E^B_vE^A_uE^B_v)\ge0$. Además $h'(u)=-a^2(1-a)^2/D(u)^2$, así que $L<\infty$. La cota no depende de la dimensión del soporte, que crece con $k$.

### 6. Anulación de la corrección: correcta
Este era el punto más delicado.
- El orden de límites es válido: primero $k\to\infty$ con $n$ fijo, para obtener $\|V^ng-g\|_2\le L\|V^nf-f\|_2$, y después $n=t_j$.
- En $\langle V^{t_j}P,V^{t_j}g\rangle$ un factor converge débilmente y el otro en norma, de modo que el límite es $\langle f,g\rangle$.
- Así, $\tau((P-F_k)h(F_k))\to\langle P,g\rangle-\langle f,g\rangle=0$. No hace falta identificar $g$ con $h(f)$.

### 7. Optimización dependiente del tiempo: correcta
- Todo POVM seguido de una decisión se reduce a un efecto $M$ en $R$. El óptimo se alcanza en una proyección.
- Como $R$ es fija, las matrices reducidas convergen en norma traza, y $P_{\rm err}^{\rm opt}(t_j;R)$ converge al error óptimo de los estados límite, que es al menos $a/2$. No se intercambian indebidamente mínimo y límite.

### 8. Saturación: correcta
- Bajo la segunda ley, $y_i(t)=y_i(0)+\sum_{r=1}^{t}x_{i-r}(0)$. El bit $x_{i-1}(0)$ no aparece en ningún $y_l$ con $l<i$, así que la salida del registro es $I/d$ para $t\ge1$.
- El error del protocolo es $1/(2d)=a/2$. Ampliar $R$ solo puede reducirlo, lo que da la cota superior.

### 9. Cuantificadores: correctos
- La cota inferior vale para cada $(\alpha_0,\alpha_1,v,R)$, y la superior para cada $R$ con el mismo circuito. El ínfimo se alcanza y puede tomarse después sobre $R$, incluso si $R$ se elige en función de las leyes.
- La exclusión de ventanas crecientes es necesaria para esta prueba: el paso 7 usa la compacidad de los efectos en una $R$ fija.

## Intentos de refutación

- **Casos de igualdad.** En el caso conmutativo, el cuadrado de (1) se anula para $u=a$ si $M=P$, para $u=1$ si $P=1,M=0$, y para $u=0$ si $P=0,M=1$. Es justo el patrón del circuito que satura.
- **Prueba independiente para $m=1$.** $E_\theta$ es una contracción idempotente, luego una proyección ortogonal, y fija $I$. Por eso $f_0$ y $f_1$ están en la esfera de diámetro $[aI,P]$, y $\|f_0-f_1\|_1\le\|f_0-f_1\|_2\le\sqrt{a(1-a)}$. Con $a=1/2$ el error límite es al menos $\frac12\left(1-\frac{1/2}{2a}\right)=\frac14$, como afirma Q6. Para $a<1/2$ esta vía es más débil y hace falta (1).
- **Desfasajes de un cúbit no conmutativos.** La misma geometría da igualdad con dos ejes ortogonales coplanares con el vector de Bloch de $P$. La cota no se viola y es ajustada también ahí.

## Clasificación

**Errores:** ninguno. **Lagunas:** ninguna.

**Precisiones expositivas recomendadas:**
1. Definir $R$ como conjunto finito de celdas con todas sus pistas. La dimensión $D_R$ depende entonces de las leyes elegidas en el ínfimo.
2. Indicar que $F_k$, $g$ y la subsucesión de promedios dependen de $\theta$. Es inocuo, porque (2) se aplica a cada ley y $K(M)$ no depende de ella. Solo $t_j$ debe ser común.
3. Decir en (2) que se trabaja en una región finita que contiene los soportes de $M$, $P$ y $F$.
4. Para $m=0$, dar la razón completa: el estado inicial es $\tau$, invariante bajo ambas leyes, y el error es siempre $1/2$.
5. Matizar «la demostración anterior es autónoma»: usa de Q5 la invariancia de la traza, la extracción de promedios y el circuito. No usa su cota inferior.

**Cierre:** la cota inferior y la saturación quedan demostradas bajo las hipótesis enunciadas. Por lo que respecta a esta revisión, puede retirarse la reserva «pendiente de revisión independiente» en cuanto a validez matemática.
