<!-- Procedencia (escrita por ~/herramientas/revision/revision_ciega.sh @ 4a4fccaecc259da07956a30c50ea620f7e21ebd9; lo que sigue a la cabecera es la respuesta sin editar)
script sha256 0bd5b169c5a1662e022af9b3d1a8d816f1dae50a2c2b6a347aa3b19c89bb14e0; biblioteca sha256 af8f09a6b0e93f91a9b34ccbeba6ef48360e8cd5c6971616365fbd9c0528d51c
estado: COMPLETED; salida: 0; motivo de fin: cli_exit_0 (estado operativo, no validación del contenido)
modelo: claude-opus-5-6, esfuerzo: high, vía: claude -p sellado (2.1.358 (Claude Code))
opus.json sha256 272b6f6dd65244c9103e55146d8dc66047b35aedada275f71c06c91e26796728
inicio: 2026-12-29T10:29:28Z  fin: 2026-12-29T10:31:49Z
documento: /home/ignac/informational-autonomy/revisiones/Q6_covarianza/prueba.md ; último commit observado: sin versionar ; sha256 de la copia enviada eeffa64f5348f16f394621100e094d3e8798b5544045ecac9cc8429ce8e6bae6
documento: /home/ignac/informational-autonomy/revisiones/Q6_covarianza/contexto.md ; último commit observado: sin versionar ; sha256 de la copia enviada 2a186616d3090d020594784fe1f95697c942727591430a3085da232408284fad
entrada_opus.txt sha256 4ea53bf0050b202adba002173e6534f8ab3c68a5852ba1f23c942fc4a32dfb81
respuesta sha256 52aa2301038e5813a7daf49d0560032bbed99ea4fff97bcb49fd627ba82e547a
-->

# Dictamen: la segunda prueba de Q6 es correcta

No encuentro ningún error ni laguna matemática en (A), (B) o (C), ni en el paso a tiempos comunes. Hay tres precisiones de redacción, ninguna de las cuales afecta a una conclusión. **Se puede cerrar.** Todo está comprobado a mano, sin ejecutar nada.

| Afirmación | Dictamen |
|---|---|
| (A), dimensiones distintas, positividad simple | Correcta |
| (B), ambas cotas | Correcta; precisión 1 |
| Adjuntos y papel de $T_i^*T_i$ | Correcto; precisión 2 |
| Optimalidad y saturación | Correcta |
| $\tau(\lvert F_1-F_2\rvert)\le 2a(1-a)$ | Correcta |
| Discriminación frente a exclusión | Correcta; precisión 2 |
| (C) y tiempos comunes | Correcta |
| Relación con el cuadrado | Identidad exacta |
| Ejemplo de marginales | Correcto; precisión 3 |

## 1. Lema (A)

- **Covarianza.** $\omega_j$ es un estado porque $T$ es positiva y unital. De $\omega_j(P^2)\le u_j$ sale $\omega_j((P-u_j)^2)\le u_j(1-u_j)$, e igual para $M$.
- **Medias.** La de $\omega_j(PM)$ es $\tau(T(PM))=\tau(PM)=z$. La de $u_jv_j$ es $x$ porque $T(P)$ es diagonal en esa base; los elementos no diagonales de $T(M)$ no intervienen.
- **Positividad completa.** No se usa: $T$ sólo aparece compuesta con estados vectoriales. La transposición, por ejemplo, está cubierta.
- **Dimensiones distintas.** Sólo cuenta que se conserve la traza normalizada.

Las hipótesis son necesarias, ya con $d=2$ y $P=|0\rangle\langle0|$ ($d=1$ es trivial):

- **Trazas sin normalizar.** Con $T:M_2\to\mathbb C$, $T(B)=\tau(B)$ y $M=P$, resultaría $|1-\tfrac14|\le\tfrac14$, que es falso. Con trazas normalizadas, el mismo ejemplo satura (A): $\tfrac14=\tfrac14$.
- **Sin positividad falla (B).** Sean $T_0(Z)=cZ$ con $c>1$ en la subálgebra diagonal, $T_1=\tau(\cdot)I$, $M_0=I-P$ y $M_1=P$. Entonces $X=(2-c^2)/4<\tfrac14=a^2$.
- **Sin conservar la traza falla (A).** Con $T(B)=\langle1|B|1\rangle I$ y $M=P$, se tiene $z=\tfrac12$ y $x=0$.

## 2. Cotas (B)

Se cumple $\sum_i y_i=n(1-a)-1+X$. Al cancelar $X^2$ queda
$$a^2\le X\,[n(1-a)-1+2a]=X\,[1+(n-2)(1-a)].$$
Con $I-P$, $X$ pasa a $1-X$ y $a$ a $1-a$, y el numerador es $1+(n-2)a-(1-a)^2=a(n-a)$. Los extremos $a=0,1$ son consistentes.

**Precisión 1.** «Es importante conservar el valor absoluto» no es exacto. Basta $z-x\le\sqrt{xy}$ para todo par de efectos: si $X\ge a$, la cota inferior es trivial, y la superior sale de aplicar esa misma desigualdad a $I-P$. Reparación: «es cómodo».

## 3. Adjuntos, discriminación y exclusión

$T^*$ también es positiva, unital y conserva la traza. Por tanto $F_i=T_i^*T_i(P)$ es un efecto de traza $a$ y $X=\sum_i\tau(F_iM_i)$.

La advertencia sobre salidas arbitrarias es necesaria. El contraejemplo mínimo es $d=2$, $P=|0\rangle\langle0|$, $T_0=\mathrm{id}$, $T_1=\mathrm{Ad}_X$. Con las salidas $T_i(P)$, según se asignen los resultados, la suma vale $0<\tfrac14$ o $1>\tfrac34$.

**Precisión 2.** Conviene decir que los estados discriminados son $F_i/a$, no $T_i(P)/a$. Las cotas explícitas son:

- **Error de discriminación:** $\ge\dfrac{a(n-1)^2}{n[1+(n-2)a]}$
- **Error de exclusión:** $\ge\dfrac{a}{n[1+(n-2)(1-a)]}$

Ambas valen $a/2$ para $n=2$ y difieren para $n>2$ si $0<a<1$. La abstención sobre saturación dinámica para $n>2$ es correcta.

## 4. Optimalidad y saturación

La construcción da
$$a+(1-a)\frac{a(n-1)}{1+(n-2)a}=\frac{a(n-a)}{1+(n-2)a}.$$
El complemento da la cota inferior. Para $a$ irracional basta $P=(a/r)1_A$, con $r\downarrow a$ racional, por linealidad y continuidad.

Dos complementos confirman la cautela del texto:

- **La aproximación es inevitable en $M_d$.** Para $0<a<1$, la igualdad en (B) obliga a que cada término de la sección 4 sea nulo. Eso fuerza $\omega_j(P-P^2)=0$ para todo $j$, luego $P$ es proyección y $ad$ es entero.
- **No hay saturación en toda dimensión.** Para $d=2$, $a=\tfrac12$ y cualquier $n$, los vectores de Bloch de $F_i$ están en la bola de centro $p/2$ y radio $\tfrac12$ si $P$ es pura. Resulta $\tfrac14\le X\le\tfrac34$, también para $P$ no pura. Para $n=3$ las cotas universales son $\tfrac16$ y $\tfrac56$. Como $d=3$ queda excluida por $ad\notin\mathbb Z$, la dimensión mínima que satura es $4$, que la construcción alcanza.

Para $n=2$, el máximo de $X$ es $a+\tfrac12\tau(|F_1-F_2|)\le a(2-a)$, lo que da la cota enunciada.

## 5. Tiempos comunes

- **Promedios.** Los pares suman a lo sumo $2\sum_{k\le N}(k-1)/k<2N$, así que la norma al cuadrado es $O(1/N)$. La sucesión es común a ambas leyes porque se trabaja con la tupla conjunta.
- **Aplicación de (B).** Los $T_{i,N}$ parten de la misma álgebra de $R$, llegan a un álgebra local finita y cumplen las hipótesis. La convergencia se extiende a todo $M_i$ por linealidad.
- **Paso a instantes.** El límite interior es $\langle U^{n_k}B,SP\rangle$ y el exterior $\langle SB,SP\rangle$. Es el mismo $S^*S$ que aparece en (C), por lo que no se confunden promedios con instantes.
- **Conclusión.** $t_k\ge k$ asegura tiempos positivos que tienden a infinito. La convergencia en norma traza controla el óptimo uniformemente, y el límite superior es al menos $a^2/(2a)=a/2$.
- **Igualdad.** En la construcción de Q5, $y_i(t)$ contiene $x_{i-1}(0)$, ausente de las paridades anteriores. Las salidas son $P$ e $I/d$, con error $1/(2d)=a/2$. Ampliar $R$ no aumenta el error óptimo.

## 6. Relación con el cuadrado

Desarrollando, ambos lados valen $[1-2b(1-b)]uv+b^2(1-u-v)-2b(1-b)w$, así que la identidad es exacta. La suma da el coeficiente $2a-1+n(1-a)=1+(n-2)(1-a)$. El $b$ óptimo está en $(0,1)$ y vale $a$ para $n=2$. Conviene recordar que se cambia el parámetro $a$ de $K$, no la traza de $P$.

## 7. Ejemplo de marginales

$F=(I+X/\sqrt2)/2$ y $G=(I+Z/\sqrt2)/2$, de donde $(F-G)^2=I/4$. La cota clásica $2\ell/\sqrt2=(\sqrt2-1)/2\approx0{,}207$ es correcta y se alcanza con las inversiones disjuntas. El alcance declarado también es correcto. La dimensión 2 es la mínima con operadores que no conmutan.

**Precisión 3.** El texto llama «esperanzas condicionales» a $F$ y $G$, y añade «No conmutan». Quienes no conmutan son los operadores $F$ y $G$. Las esperanzas, como mapas, **sí** conmutan: $E_XE_Z=E_ZE_X=\tau(\cdot)I$. Reparación: «$F=E_X(P)$ y $G=E_Z(P)$ son imágenes de $P$ por esperanzas condicionales; los operadores $F$ y $G$ no conmutan».

## Cierre

No queda ninguna obligación matemática pendiente para lo que el texto afirma. Basta incorporar las tres precisiones, sin otra ronda. No he podido cotejar las referencias a la «primera prueba» (idempotente y cálculo funcional) ni al informe de Q6, porque no están en el material; ningún paso depende de ellas.
