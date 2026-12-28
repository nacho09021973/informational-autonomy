# VI · Identificabilidad interna de la ley

**Derivaciones candidatas · 28 de diciembre de 2026.** Sin revisión independiente ni reivindicación de prioridad. El contrato es distinto del de [V-E a V-G](OBSERVADORES.md). Allí el lector es externo a la fuente y busca un signo. Aquí el registro forma parte del universo, evoluciona con él y debe distinguir entre leyes. Las cotas de un nivel no se trasladan al otro.

**Pregunta.** ¿Con qué error puede un registro finito, interno a un universo reversible, distinguir la ley que lo gobierna y conservar esa distinción?

**Respuesta candidata.** Con $m$ bits preparados y el resto del universo uniforme, el mejor error sostenido entre dos leyes equiprobables es exactamente $2^{-(m+1)}$. Sin preparación, el registro no contiene información sobre la ley.

## VI-A. Contrato

* El universo es un autómata celular reversible sobre $\mathbb Z$, con alfabeto finito. Su regla $F_\theta$ depende de $\theta\in\lbrace 0,1\rbrace$, equiprobable y fija en el tiempo.
* El registro $R$ es una región finita y fija con $|S|$ configuraciones posibles. Puede ser parte de las variables de unas celdas, no necesariamente celdas completas.
* En $t=0$ el registro está en un estado $s_0$, el mismo para ambas leyes. Las demás variables son independientes y uniformes, y su distribución no depende de $\theta$.
* No hay intervención posterior. La decisión se toma a partir de $R(t)$. Puede ser aleatoria y conocer $t$.

Se escribe $\mu$ para la medida uniforme sobre configuraciones, $A=\lbrace R=s_0\rbrace$ y $a=\mu(A)=1/|S|$. El estado inicial es $\mu$ condicionada a $A$. Como $F_\theta$ es biyectiva, preserva $\mu$. El error óptimo en el instante $t$ es

$$
P_{\rm err}(t)=\tfrac12\sum_{s}\min_\theta P_\theta(R(t)=s).
$$

## VI-B. Sin preparación no hay información

Si también $R$ empieza uniforme, la configuración completa tiene ley $\mu$ en todo instante y para ambas leyes. Por tanto

$$
I(\theta;R(t))=0\qquad\text{para todo }t,
$$

y lo mismo vale para cualquier región, incluido el universo entero. La memoria de un observador interno en el instante $t$ es parte de esa configuración.

La afirmación se refiere a un instante. Quien lee la historia de una celda en varios tiempos dispone de una memoria que este contrato no incluye en el universo, y sí puede distinguir leyes.

## VI-C. Construcción

Cada celda contiene dos bits $(x_i,y_i)$. Las dos leyes son

$$
x_i(t+1)=x_{i-1}(t),\qquad
y_i(t+1)=y_i(t)\oplus\theta\,x_{i-1}(t).
$$

Son homogéneas, de radio 1 y reversibles, con inversa $x_i(t)=x_{i+1}(t+1)$, $y_i(t)=y_i(t+1)\oplus\theta\,x_i(t+1)$. El registro es $R=(y_1,\ldots,y_m)$, preparado en $0^m$, luego $|S|=2^m$.

* Con $\theta=0$, $R(t)=0^m$ siempre.
* Con $\theta=1$, $y_i(t)=\bigoplus_{k=1}^{t}x_{i-k}(0)$. Para $t\ge1$ la fila $i$ contiene $x_{i-1}(0)$, que no aparece en las filas anteriores. Las $m$ formas lineales son independientes y $R(t)$ es uniforme.

La decisión «$\theta=0$ si y sólo si $R=0^m$» es óptima, y

$$
P_{\rm err}(t)=2^{-(m+1)}\qquad\text{para todo }t\ge1 .
$$

## VI-D. Cota inferior

**Teorema candidato.** Bajo el contrato VI-A, para todo par de leyes,

$$
\limsup_{t\to\infty}P_{\rm err}(t)\ge\frac{1}{2|S|}.
$$

**Demostración.** Sea $p_\theta(t)=P_\theta(R(t)=s_0)=\mu(A\cap F_\theta^{-t}A)/a$ la probabilidad de encontrar el registro en su estado inicial.

1. El operador $U_\theta f=f\circ F_\theta$ es unitario en $L^2(\mu)$ y $p_\theta(t)=\langle 1_A,U_\theta^t1_A\rangle/a$. Por el teorema espectral, $p_\theta$ es la transformada de Fourier de una medida positiva $\sigma_\theta$ en el círculo. Separando sus átomos de su parte continua, $p_\theta=\varphi_\theta+\psi_\theta$.
2. $\varphi_\theta(t)=\sum_z\sigma_\theta(\lbrace z\rbrace)z^t$ es casi periódica y $\varphi_\theta(0)$ es la masa atómica total. El átomo en $z=1$ es $\lVert\Pi_\theta1_A\rVert^2/a$, con $\Pi_\theta$ la proyección sobre las funciones invariantes. Las constantes son invariantes, luego ese átomo es al menos $\langle1_A,1\rangle^2/a=a$. Así $\varphi_\theta(0)\ge a$.
3. Dado $\eta>0$, por casi periodicidad conjunta el conjunto de tiempos $t>0$ con $|\varphi_\theta(t)-\varphi_\theta(0)|<\eta$ para ambas leyes tiene densidad inferior positiva.
4. Por el lema de Wiener, la media temporal de $|\psi_\theta|^2$ tiende a cero. Entonces $|\psi_\theta(t)|<\eta$ salvo en un conjunto de densidad nula.
5. Hay por tanto infinitos $t$ con $p_0(t),p_1(t)\ge a-2\eta$. En ellos $P_{\rm err}(t)\ge\tfrac12\min(p_0,p_1)\ge a/2-\eta$. Como $\eta$ es arbitrario, se obtiene la cota. ∎

Junto con VI-C, el ínfimo sobre leyes, preparaciones y decisiones del error límite superior con $|S|=2^m$ es

$$
\varepsilon_m^{\ast}=2^{-(m+1)},
$$

y se alcanza. Retener la distinción con error $\delta$ requiere $\lceil\log_2\bigl(1/(2\delta)\bigr)\rceil$ bits preparados. En particular, $P_{\rm err}(t)\to0$ es imposible con un registro finito.

**Varias leyes.** Con $L$ leyes equiprobables el argumento es idéntico y el error en $s_0$ es al menos $(L-1)/L$ veces la menor probabilidad de retorno. Resulta $\limsup P_{\rm err}\ge(L-1)/(L|S|)$. No se ha estudiado si se alcanza para $L>2$.

## VI-E. Límites

* **Fiabilidad por instante, no por historia.** En VI-C con $\theta=1$, la recurrencia de Poincaré implica que $R(t)=0^m$ infinitas veces con probabilidad 1. La decisión falla infinitas veces. Una corrección simultánea para todo tiempo es imposible en esa construcción.
* **La cota supone que se lee exactamente lo que se preparó.** Si se preparan $m$ bits y se lee una región mayor, la demostración no se aplica. En VI-C, leer también los bits $x$ del bloque no mejoró el error en los casos enumerados abajo.
* **El entorno uniforme es esencial.** Si $x_0(0)=1$ y todos los demás bits del universo son cero, el pulso escribe $y_1=\theta$ en el primer paso y después se aleja, sin volver a alterar ese bit. El error es cero para todo $t\ge1$. El coste está en la preparación del entorno.
* **El registro no es un agente.** Detecta si existe un acoplamiento que lo desordena. No prepara experimentos ni se prepara a sí mismo, y no se ha construido dentro del universo el mecanismo que lee los $m$ bits conjuntamente.
* **Dos leyes elegidas a propósito.** No se afirma que cualquier par de leyes reversibles sea distinguible.

## Control finito

El fragmento simula la regla de VI-C, enumera todas las condiciones iniciales del entorno que influyen en el bloque y compara el error óptimo exacto con $2^{-(m+1)}$. Cubre $m\le4$ y $1\le t\le8$, leyendo sólo $y$ o leyendo $x$ e $y$. No comprueba VI-D, que es un enunciado asintótico. No forma parte de `verificar.py`.

```python
from collections import Counter
from fractions import Fraction
from itertools import product

def ley(m, t, theta, leer_x):
    n = t + m + 1                      # anillo sin envoltura sobre el registro
    registro = range(t + 1, t + 1 + m)
    c = Counter()
    for x in product((0, 1), repeat=n):
        y = [0] * n                    # y fuera del registro no influye
        for _ in range(t):
            y = [y[i] ^ (theta & x[i - 1]) for i in range(n)]
            x = [x[i - 1] for i in range(n)]
        c[tuple(y[i] for i in registro)
          + (tuple(x[i] for i in registro) if leer_x else ())] += 1
    return c, 2 ** n

for leer_x in (False, True):
    for m in range(1, 5):
        for t in range(1, 9):
            p, n = ley(m, t, 0, leer_x)
            q, _ = ley(m, t, 1, leer_x)
            error = Fraction(sum(min(p[s], q[s]) for s in p), 2 * n)
            assert error == Fraction(1, 2 ** (m + 1)), (leer_x, m, t, error)
print("VI-C: 64 casos, error 2^-(m+1)")
```

## Antecedentes

Búsqueda preliminar en OpenAlex y alphaXiv, el 28 de diciembre de 2026. No se localizó el enunciado de VI-D, pero la búsqueda se hizo antes de fijar la constante y no acredita novedad. Las herramientas son estándar en teoría ergódica.

- [Cona, 2026](https://doi.org/10.5281/zenodo.24812767). Prepublicación sin revisión por pares. Identificabilidad de autómatas elementales desde la historia de una celda, con un observador externo. Prueba que las 28 reglas permutivas producen bits justos independientes y son indistinguibles. Plantea como abierto el caso reversible.
- [Gonda, Fankhauser y De les Coves, 2026](https://arxiv.org/abs/2608.25800). Observadores internos con dinámica reversible. Lo que aprenden depende de su estado inicial preparado. Estudian el estado de otro sistema, no la ley. El caso sin preparación es cercano a VI-B.
- [Hellman y Cover, 1970](https://doi.org/10.1214/aoms/1177696958). Error asintótico óptimo al distinguir dos hipótesis con memoria finita, sin exigir reversibilidad. Consultado sólo el resumen.
- [Aharonov, Ben-Or, Impagliazzo y Nisan, 1996](https://arxiv.org/abs/quant-ph/9611028). Límites del cómputo reversible con ruido. Consultado sólo el resumen.
- [Wolpert y Kipper, 2024](https://doi.org/10.3390/e26020170). Sistemas de memoria y segunda ley. Consultado sólo el resumen.

**Prioridad de revisión.** Los pasos 2 a 4 de VI-D, por una persona con formación en teoría ergódica. Después, buscar si el enunciado ya es conocido.

**Pregunta pendiente.** ¿Qué cota vale cuando se preparan $m$ bits y se lee una región mayor?
