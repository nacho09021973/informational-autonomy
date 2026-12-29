<!-- Procedencia (escrita por ~/herramientas/revision/revision_ciega.sh @ 4a4fccaecc259da07956a30c50ea620f7e21ebd9; lo que sigue a la cabecera es la respuesta sin editar)
script sha256 0bd5b169c5a1662e022af9b3d1a8d816f1dae50a2c2b6a347aa3b19c89bb14e0; biblioteca sha256 af8f09a6b0e93f91a9b34ccbeba6ef48360e8cd5c6971616365fbd9c0528d51c
estado: COMPLETED; salida: 0; motivo de fin: cli_exit_0 (estado operativo, no validación del contenido)
modelo: claude-opus-5-5, esfuerzo: high, vía: claude -p sellado (2.1.358 (Claude Code))
opus.json sha256 b0e1363dc9d70b3959dcc5251a2fec3b43903f49828418d60b048b2d493dcd89
inicio: 2026-12-29T08:48:40Z  fin: 2026-12-29T08:52:15Z
documento: /home/ignac/informational-autonomy/revisiones/Q5/Q5.md ; último commit observado: sin versionar ; sha256 de la copia enviada 931bc3d5a3464a8c20c9605b7ff9e0f1bfef0d471a2ab39bb62ce1bc359b8c5b
entrada_opus.txt sha256 32da88781010bd7d65aed36279813ca364f71c130d6550b94d00ab87ea0954ee
respuesta sha256 a2a2f50e70d5d7cb5613793a1dcd2d828905d491d59aa5d75dbd7118bc23e12b
-->

# Auditoría de Q5: error óptimo con preparación común

## Dictamen

La prueba es correcta y no encuentro ningún paso injustificado que afecte al resultado. Queda una obligación en el **enunciado**: la red debe ser infinita. Para redes finitas el teorema es falso, como se muestra en §0. El resto son detalles expositivos, que separo de las lagunas en cada paso. No he podido revisar las referencias externas (VI-C y Q4), pero la construcción de saturación se puede reconstruir desde el propio texto y la verifico así.

---

## §0. Enunciado: hipótesis implícita que hay que escribir

**La red debe ser infinita** (por ejemplo $\mathbb Z^D$). En una red finita, $U=U_0\oplus U_1$ es unitario en dimensión finita. Por aproximación simultánea de Dirichlet/Kronecker sobre sus autovalores existen $t\to\infty$ con $U^t\to I$. Para ambas leyes a la vez, $\rho_\theta(t)\to P$, así que $\limsup_t P_{\rm err}^{\rm opt}=1/2$ para cualquier elección de leyes.

La construcción de §4 lo confirma. En un anillo de longitud $L$, con $t=2L$, cada $y_i(t)$ es la paridad total sumada dos veces, es decir 0, y la salida vuelve a ser exactamente $P$.

El texto lo sugiere ("estado tracial producto", "densidad de las matrices locales"), pero no lo dice.

- **Obligación:** añadir "red infinita" al enunciado.
- La cota inferior vale en ambos casos. Sólo la igualdad depende de esta hipótesis.

---

## §1. Desigualdad para promedios: correcta

- **Invariancia de $\tau$.** $\tau\circ\alpha$ es un estado tracial porque $\alpha$ es un automorfismo. En cada álgebra local $M_{2^k}$ es por tanto la traza normalizada, y por densidad $\tau\circ\alpha=\tau$. El texto omite que $\tau\circ\alpha$ es tracial. *Detalle expositivo.*
- **Densidad inicial.** El estado es $\omega(X)=\operatorname{Tr}(PX_{\rm reg})\,\tau(Y)=\tau(dP\,X)$. Con $\alpha$ igual al inverso del automorfismo de Heisenberg, la probabilidad es $d\,\tau(M\alpha^t(P))$. Correcto.
  - La convención es indiferente. Con $\beta=\alpha^{-1}$ ambos pasos son simétricos: $\langle M,U_\alpha^{n_j-n_i}P\rangle=\langle U_\beta^{n_j}M,U_\beta^{n_i}P\rangle$.
- **Bloque positivo.** $\begin{pmatrix}P&C\\C^*&M\end{pmatrix}=\binom{v}{w}\binom{v}{w}^*\otimes I\ge0$. La positividad se conserva:
  - $\alpha^n\otimes\mathrm{id}_2$ es un $*$-homomorfismo, luego completamente positivo;
  - los promedios convexos conservan positividad;
  - todo vive en un álgebra local finita, porque los tiempos son finitos y la propagación es finita.
- **Complemento de Schur.** Con $A'=A+h$ y $B'=B+h$ invertibles, la positividad equivale a $\|A'^{-1/2}DB'^{-1/2}\|\le1$. Escribiendo $Z=B'^{1/2}A'^{1/2}$:
  $$|\tau(KZ)|^2\le\tau(KK^*)\,\tau(Z^*Z),\qquad \tau(KK^*)\le\|K\|^2\tau(1)\le 1,\qquad \tau(Z^*Z)=\tau(A'B').$$
  El límite $h\downarrow0$ es trivial. Además $\tau(D)=\tau(C)=\langle w,v\rangle/d$ por invariancia.
- **Extensión a efectos.** $B$ depende linealmente de $M$. Con $M=\sum\lambda_i|w_i\rangle\langle w_i|$ y $\lambda_i\ge0$, se suma. El texto no menciona que se usa $\lambda_i\ge0$. *Detalle.* En realidad, más adelante basta el caso de rango uno.

**Observación de fondo, a favor del texto.** Para un solo tiempo se tiene $\tau(\alpha^n(P)\alpha^n(M))=\tau(PM)$, y la desigualdad es trivial. Su contenido aparece sólo al promediar, porque $\tau(AB)=N^{-2}\sum_{k,l}\tau(\alpha^{n_k-n_l}(P)M)$ mezcla diferencias de tiempos, algunas negativas. Por eso hace falta el paso 2, y por eso es correcto no afirmar nada sobre medias de Cesàro.

---

## §2. Límites débiles, cuantificadores y tiempos comunes: correcto

- **$U_\theta$ unitario.** Es isométrico por la invariancia de $\tau$ y tiene rango denso porque $\alpha$ es sobreyectivo. El texto no lo justifica. *Detalle.*
- **Compacidad.** Por separabilidad, la bola unidad es secuencialmente compacta en la topología débil de operadores. La extracción diagonal es correcta.
- **Tiempos comunes.** Este es el punto crítico, y está bien resuelto. La subsucesión se extrae para $U_0\oplus U_1$ conjuntamente, así que $T=T_0\oplus T_1$ se obtiene con los mismos $n_j$. Si se extrajera por separado para cada ley, el argumento no daría una cota sobre el error conjunto.
- **Límite iterado.**
  - La identidad $U^{n_j-n_i}=(U^{n_i})^*U^{n_j}$ es correcta.
  - El límite interior en $j$, con $i$ fijo, usa la convergencia débil de $U^{n_j}Y$.
  - El límite exterior usa la de $U^{n_i}X$ contra el vector fijo $TY$.
  - La diagonal $j(i)$ impone sólo un número finito de restricciones: $d^2$ elementos de base, $Y=P$ y dos leyes.
  - Se puede tomar $j(i)\ge 2i$, y entonces $t_i\ge i>0$.
  - **Los tiempos positivos son esenciales**, porque los negativos corresponden a la ley inversa. Están garantizados.
- **Definición de $\rho_\theta$.** Es el límite de matrices densidad en dimensión finita, luego un estado, y la convergencia es en norma traza. La fórmula $\operatorname{Tr}(M\rho_\theta)=d\langle T_\theta M,T_\theta P\rangle$ usa que $M$ es hermítico. Correcto.
- **Paso a convergencia en norma (Banach–Saks).** Es necesario, porque $\langle A,B\rangle$ no es conjuntamente continuo en la topología débil. El argumento es correcto:
  - Se trabaja en la suma directa finita de copias.
  - Se elige una subsucesión con $|\langle z_{j_k},z_{j_l}\rangle|\le1/k$.
  - Entonces $\|\bar z_N\|^2\le (R^2+2)/N$.
  - La subsucesión conserva el límite débil $T$.
  - El caso de $M$ se obtiene por linealidad sobre la base.
  - $\tau(A_NB_N)=\langle A_N,B_N\rangle\to\langle T_\theta P,T_\theta M\rangle$, que es real porque es límite de reales.

  De aquí $\rho_\theta\ge P/d$.

---

## §3. Decisión: correcta

- Si $\rho_0,\rho_1\ge Q\ge0$, entonces $\tfrac12[\operatorname{Tr}M\rho_0+\operatorname{Tr}(I-M)\rho_1]\ge\tfrac12\operatorname{Tr}Q$. Con $Q=P/d$ esto da $1/(2d)$.
- **Lectura dependiente de $t$.** La cota se aplica a los estados $\rho_\theta(t_i)$, no a un efecto fijo. La condición $|\operatorname{Tr}(MX)|\le\|X\|_1$ para $0\le M\le I$ da convergencia uniforme, y por tanto el mínimo sobre $M$ converge a lo largo de $t_i$.
- Así $\limsup\ge\lim_i\ge1/(2d)$.
- Las mediciones con más resultados se reducen a un efecto de decisión binaria.
- La cota inferior sólo usa automorfismos que preservan $\tau$, así que cubre cualquier lectura de "regla".

---

## §4. Saturación: correcta, con una salvedad de definición

La construcción reconstruida es la siguiente. En $\mathbb Z$ hay dos pistas, $x$ e $y$.

- Ley 0: $x_i\leftarrow x_{i-1}$.
- Ley 1: el mismo desplazamiento seguido de $\mathrm{CNOT}(x_i\to y_i)$.
- La entrada es diagonal y las puertas permutan la base computacional, así que la dinámica es clásica estocástica.
- Bajo la ley 1, $y_i(t)=\bigoplus_{s=1}^t x_{i-s}(0)$. Sea $j<i$:
  - $y_i(t)$ contiene $x_{i-1}(0)$;
  - $y_j(t)$ sólo contiene índices $\le j-1<i-1$, es decir, no contiene $x_{i-1}(0)$.

  Por tanto las paridades son independientes y uniformes, y la salida es $I/d$ para todo $t\ge1$.
  - El argumento sigue valiendo si el CNOT se aplica antes del desplazamiento.
  - También vale para cualquier conjunto finito de celdas ordenadas en la dirección del desplazamiento.
- **Error.** $\|P-I/d\|_1=2(1-1/d)$, luego el error es $1/(2d)$ en todo $t\ge1$. Para $m=2$ da $1/8$.

**Salvedad.** El desplazamiento de una pista es un QCA en el sentido de Schumacher–Werner, pero tiene índice GNVW distinto de 0 y no es un circuito de profundidad finita. Si "regla unitaria local" se entiende como circuito o esquema particionado, la construcción no cumple la definición tal cual.

**Reparación:** añadir una pista auxiliar $z$ desplazada en sentido contrario, también en estado tracial y nunca acoplada a $y$. La composición tiene índice 1 y es implementable con capas de SWAP. Las salidas en $y_1,\dots,y_m$ no cambian. Es una precisión de definición, no una laguna de la prueba.

La frase sobre Q4 no se puede verificar aquí y no interviene en Q5.

---

## Cierre

| Paso | Estado | Pendiente |
|---|---|---|
| Enunciado | Incompleto | Exigir red infinita (contraejemplo finito: el límite superior vale 1/2) |
| §1 | Correcto | Detalles: $\tau\circ\alpha$ tracial; $\lambda_i\ge0$ |
| §2 | Correcto | Detalle: unitariedad de $U_\theta$ |
| §3 | Correcto | — |
| §4 | Correcto | Precisar qué cuenta como "regla"; si se exige circuito, añadir la pista contraria |

**Con la hipótesis de red infinita añadida al enunciado, la prueba basta y el teorema queda establecido.** Sin ella, la cota inferior sigue valiendo, pero la igualdad es falsa.
