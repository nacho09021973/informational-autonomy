# Auditoría de E5

Ficheros de comprobación de una auditoría adversarial de `lean/E5.lean` en el commit
`af1a4dd3cf3ad353a27702d813dd90b1f6067c13`. La hizo Claude (IA) por encargo humano.
No ha pasado una revisión humana independiente.

| Fichero | Contenido | Ejecución |
|---|---|---|
| `Y.lean` | Copia de E5 en ese commit, más el espacio `Aud` con tres teoremas | `lean Y.lean` (Lean 4.37.1) |
| `reproduccion.py` | Reglas, recuentos 1.024 / 114 / 0, longitud separadora 6 y controlador de un bit | `python3 reproduccion.py` |
| `hipotesis.py` | Contraejemplos al retirar `Inv`, `Hits`, `Covers`, la tercera posición, las acciones inversas o las copias | `python3 hipotesis.py` |
| `seis_estados.cpp` | Búsqueda de controladores con m = 6 o 7 estados totales | `g++ -O3 -o /tmp/m seis_estados.cpp && /tmp/m 6 0` |

Los contraejemplos de `hipotesis.py` están comprobados en Python, no en Lean. Los de la
tercera posición, las acciones inversas y las copias usan una lectura `r` constante.

## Teoremas de `Aud`

- `general`: la cota de E5 sin descomponer la memoria en (q,b).
- `noApart`: sin `Apart` bastan cero estados auxiliares. `lean/E5SinApart.lean` ya prueba
  lo mismo con otra tabla.
- `six`: un controlador de seis estados totales que se alinea en cinco pasos.

## Seis no es el mínimo general

En `six`, la memoria sola decodifica la posición. Con ese requisito seis es el mínimo.
Si la posición se decodifica con la memoria y el sensor, bastan cinco: lo prueba
`E6.Four.five_optimal` en la rama `codex/e6-cinco-estados` (`44c63b5`), que compila con
Lean 4.37.1. El informe de la auditoría presentó seis como el óptimo sin esta precisión
y afirmó que la cota de cinco no se alcanzaba. Eso era un error.
