# Auditoría de E11.16

Auditoría de la sección 16 de [`E11.md`](../../E11.md) en el commit `e2435eb` de la rama `research/e11-autoprediccion` (PR #18). La hizo Claude (IA) por encargo humano, el 2 de enero de 2027. No ha pasado una revisión humana independiente. `E11.md` no se modifica.

**El teorema se sostiene para lo que enuncia**: intervalos de sitios consecutivos, en el instante inicial, con las preparaciones elegidas y en el límite de T y N/T grandes. La prueba del coste contiene una desigualdad falsa que se repara en una línea. «El resumen» es el texto que presentaba el resultado en la conversación, no un fichero del repositorio, y afirma más de lo que se demuestra.

## Veredicto por afirmación

«Demostrado» significa que he rehecho la prueba en papel y no encuentro hueco. «Calculado» significa comprobado con una implementación propia, distinta de la del autor.

| Afirmación | Veredicto | Base |
| --- | --- | --- |
| Regla fija, independiente de N y T, con 3 bits y radio 3 | Correcta | Demostrado y calculado |
| Recuperación permanente desde la ronda T | Correcta para las preparaciones elegidas | Demostrado y calculado |
| Error cero | Correcta solo dentro de ese conjunto de preparaciones | Demostrado; fuera de él falla |
| Invisibilidad exacta, longitud 3T/16 | Correcta para intervalos consecutivos en t=0, incluso si el observador conoce su posición | Demostrado y calculado |
| «Inaccesible para cualquier región suficientemente pequeña» | Falsa si la región puede ser dispersa: tres sitios bastan | Contraejemplo exacto |
| Coste Θ(N/T) | Correcto en orden, pero la prueba escrita tiene un paso falso reparable | Demostrado tras la reparación |
| «Asintóticamente óptimo» | Solo en orden; las constantes distan un factor de unos 550 | Demostrado (orden), calculado (factor) |
| Marcas externas: ninguna | Correcta para la regla; la preparación sí lleva una estructura oculta | Demostrado |
| Versión de radio uno, 32 estados, 3T | Correcta; conserva la invisibilidad | Demostrado y calculado |
| «Contraejemplo a la imposibilidad general» | Exagerada: E11 no demostró una imposibilidad general | Lectura de la sección 15 |
| Novedad | No verificada; hay antecedentes cercanos | Búsqueda limitada |

## El paso falso está en la sección 16.2

El texto afirma que un bloque inactivo falla con probabilidad a lo sumo 4·Pr(S\_l ≥ d). Esa cota cubre los prefijos, pero el bloque exige también la condición sobre los sufijos. Contando ambos, la unión daría 8·Pr, cuyo límite es 1,27 y no sirve.

El recuento exacto confirma que la desigualdad escrita se incumple:

| k = l | Fallo exacto | Cota del texto |
| --- | --- | --- |
| 144 | 0,683 | 0,719 |
| 256 | 0,701 | 0,697 |
| 400 | 0,711 | 0,684 |

**Reparación.** Basta exigir que todos los prefijos tengan valor absoluto a lo sumo d/2. Cada sufijo es el total menos un prefijo, así que queda acotado por d. Por el límite browniano, ese suceso tiene probabilidad positiva uniforme, cercana a 0,009 en el peor caso. El coste por bloque sigue siendo O(1) y la conclusión Θ(N/T) no cambia.

## Lo que el resumen dice de más

### Tres sitios separados pueden delatar el mensaje

Ningún par de sitios, esté donde esté, contiene información. Tres sí pueden contenerla: el segundo sitio de un tramo de tipo 0 y los dos primeros del tramo siguiente. Su producto tiene un valor medio proporcional al mensaje.

- En la instancia de 36 sitios del propio control, los sitios 1, 12 y 13 revelan el mensaje con certeza en las 512 preparaciones: su producto es siempre −b.
- En la preparación real con k=64 (T=512) y partición conocida, la ventaja es 0,0082. Con k=400 baja a 0,00008.
- Si el observador desconoce la traslación, la fuga se diluye por un factor del orden de T, pero no es cero.

El texto de 16.5 ya avisa de que no protege sitios dispersos. El resumen pierde ese matiz. Es una diferencia importante con el problema original de los planos, donde el signo es invisible para quien no tenga un plano completo.

### La recuperación no tolera un solo signo erróneo

Hay una cantidad conservada. Se multiplican los signos de cada una de las tres clases de posiciones módulo 3. La regla cambia los tres productos a la vez, de modo que su igualdad o desigualdad se conserva siempre.

El estado final correcto exige que los tres sean iguales. Invertir un signo inicial rompe esa igualdad, y **siempre quedará algún sitio equivocado, por mucho que se espere**. En 300 preparaciones simuladas con un signo invertido fallaron las 300. Como máximo una cuarta parte de todas las palabras iniciales puede llegar a un consenso. El documento no afirma robustez, pero «error cero» y «permanente» pueden sugerirla.

### La invisibilidad está probada en t=0

El cono causal la extiende algo: tras t rondas sigue oculta toda ventana de w sitios con w + 5t ≤ s. Eso cubre hasta t cercano a 3T/80. Para tiempos posteriores no hay garantía, y al final cada sitio conoce el mensaje.

### No se ha refutado un teorema previo

La sección 15 dice expresamente que su imposibilidad es específica de la regla de la sección 14. E11.16 cambia la regla y lee un producto de tres mayorías en lugar de una mayoría. No hay contradicción. Lo que cae es la conjetura de que la incompatibilidad fuese general.

### La mezcla aleatoria no elimina la estructura

La regla no recibe marcas, pero la preparación contiene una partición global en tramos, tres carriles y el mensaje repartido en tres mayorías repetidas por el anillo. Además la regla supone sincronía, orientación común y N múltiplo de tres. La dinámica descodifica un mensaje que una fuente global ya ha codificado.

## La demostración, reconstruida

1. **Mayorías.** Toda ventana de m = 4k+1 sitios de un carril contiene al menos tres bloques completos y uno activo. Con a bloques activos, la suma orientada es al menos 4d(a−1)+a, siempre positiva.
2. **Estabilización.** Con mayoría estricta en toda ventana de longitud m, cada carril muestra su signo desde el paso 2m−2 = 8k, que no supera T. El argumento de récords es correcto.
3. **Regla física.** El producto de dos signos físicos contiguos da la comparación entre vecinos a distancia tres. Por eso la regla actúa sin reconstruir la palabra auxiliar.
4. **Permanencia.** Hay una razón más simple que la del texto: si todos los signos visibles son iguales, ninguna comparación difiere y nada vuelve a cambiar.
5. **Ocultación.** Un intervalo de s sitios toca como máximo dos tramos, luego depende de dos de los tres signos. Dos signos cualesquiera son uniformes con ambos mensajes.

**Origen de 3T/16.** T es el plazo en rondas, N el tamaño del anillo y k = ⌊T/8⌋ la longitud máxima de un tramo. El texto usa como longitud mínima k/2. Cuando N/T crece, las longitudes tienden a k, así que la misma prueba protege cerca de 3T/8. El valor 3T/16 es conservador.

**Cota inferior.** Cada sitio ve como máximo 6T+1 signos iniciales. Repartir la información entre ventanas da D ≥ N/(6T+1). Vale para entradas que parten solo del signo propio y constantes, con coste medido como divergencia respecto de la ley uniforme. Es el mismo modelo que la cota superior.

**Constantes.** La construcción cuesta unos 92·N/T bits con k=400, frente a los 3,46·N/T de la sección 14, que no oculta exactamente el mensaje.

**Alcance.** El enunciado vale para T y N/T suficientemente grandes, sin umbral explícito. Con tramos de longitud k no existe ningún bloque activo si k < 43, es decir, si T < 344.

## Qué cubren los controles finitos

El programa del autor se reproduce: 4096 casos, 512 preparaciones, 36 posiciones, sin fallos.

- **Los 4096 casos** cubren todas las entradas locales relevantes para una salida que proceden de una palabra auxiliar. Junto con la identidad algebraica, verifican la regla.
- **Las 512 preparaciones** son un ejemplo simplificado, con bloques activos unánimes e inactivos alternantes. No prueban la construcción asintótica.
- **Las 36 posiciones** comprueban ventanas de once sitios consecutivos en ese ejemplo. No miran sitios dispersos.
- **Coste, existencia de los bloques y límite de T grande** quedan solo en la demostración en papel.

Mis comprobaciones, con código propio:

| Comprobación | Resultado |
| --- | --- |
| Estabilización por mayorías, anillos de 1 a 14 sitios | 55 475 casos, 0 fallos |
| Regla física y radio uno frente a la descripción auxiliar, todas las palabras con N = 6, 9, 12, 15 | 0 discrepancias |
| Preparación real, k=64, T=512, N=1728, 300 muestras | Todas correctas; la más lenta, en la ronda 170 |
| Radio uno con esa preparación, 40 muestras | Todas correctas |
| Ocultación por fuerza bruta, N=27, 16 384 palabras por mensaje | Exacta hasta 9 sitios consecutivos; se rompe con 10 |
| Parejas y ternas en ese ejemplo | Ninguna pareja informa; dos ternas sí |

## Antecedentes y novedad

**El más importante: la regla de paridad.** [Betel, de Oliveira y Flocchini](https://arxiv.org/abs/1208.2758) propusieron una regla fija de radio 4 y un bit por celda que lleva todo anillo impar a mostrar su paridad. Tenía un fallo, y [Wolnik y otros (2025)](https://arxiv.org/abs/2501.08684) publicaron la corrección con una prueba completa. He comprobado la regla corregida en todos los anillos de 9, 11, 13 y 15 sitios.

De ahí se deduce algo que esos artículos no formulan. Si se sortea una palabra uniforme con paridad b, cualquier conjunto de N−1 sitios, disperso o no, ignora el mensaje. El coste es un bit y la recuperación es exacta y permanente. Por tanto, **la frase del resumen «existe una dinámica local fija que recupera permanentemente un bit distribuido, sin error y con memoria constante», incluso con invisibilidad exacta, ya se sigue de lo conocido**.

Lo que esa regla no da es un plazo T mucho menor que N, porque leer la paridad exige que la información recorra el anillo. El contenido propio de E11.16 está ahí: plazo fijo, anillo arbitrariamente mayor y coste de orden N/T.

| Ingrediente | Antecedente | Relación |
| --- | --- | --- |
| Partículas que se aniquilan y celda que recuerda la última señal | [Bušić y otros, proposición 4](https://arxiv.org/abs/1111.4582), que atribuye el modelo a una memoria de Le Gloannec (2009) | Muy cercano a la regla de la sección 14, con cuatro estados y radio uno. Conviene citarlo |
| Clasificación de mayoría en anillos | [Kari y Le Gloannec (2012)](https://doi.org/10.3233/fi-2012-675) (solo resumen) | Misma familia de mecanismos |
| Leyes localmente idénticas y lector sencillo | [Bogdanov y otros (2016)](https://khoury.northeastern.edu/~viola/papers/bindis.pdf) | Mismo marco, con ocultación más fuerte: cualquier conjunto de k sitios. No trata dinámicas locales |
| Reparto de secretos con participantes consecutivos | [Herranz y Sáez (2025)](https://doi.org/10.1007/s10623-025-01651-7) (leído mediante resumen automático) | Estructura de acceso por intervalos, sin dinámica autónoma |
| Reparto de secretos con autómatas celulares | [Mariot y otros (2026)](https://arxiv.org/abs/2604.11362) | Revisa esa línea; usa la regla 150, el mismo producto de tres vecinos |
| Reparto XOR | [Apuntes CS407](https://courses.grainger.illinois.edu/CS407/fa2023/Scribe%2031%201.pdf) | La cita del texto respalda lo que dice |

**No encontrado.** No he localizado la combinación completa: regla fija, plazo T mucho menor que N, ocultación exacta en intervalos, error cero y coste Θ(N/T). Eso no equivale a que sea nueva.

## Límites de esta auditoría

- No hay formalización en Lean. Mi revisión en papel también puede contener errores.
- El mínimo de tres sitios dispersos y la cantidad conservada son pruebas mías sin revisar, apoyadas por los cálculos anteriores.
- De las secciones anteriores solo he revisado lo que la 16 utiliza: 13.5, 14.1, 14.2 y el enunciado de la 15.
- La búsqueda bibliográfica no es exhaustiva. Cubre peor los algoritmos distribuidos y la literatura anterior a 1995. Varias fuentes se leyeron mediante extractos automáticos.

## Reproducción

Con Python 3 y NumPy, desde la raíz del repositorio. Tarda menos de un minuto.

```bash
python3 revisiones/E11/verificacion.py
```

La semilla de las simulaciones es fija. El programa del autor está en la sección 16.5 de `E11.md`.
