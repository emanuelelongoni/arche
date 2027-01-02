package academy.arche.app

import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.max
import kotlin.math.min
import kotlin.math.round

// The same as race.ts on the site. RaceTest compares the two on the cases of apps/shared/race.json.

/** A run: the seconds for each half kilometre, and perhaps a rest of `secs` seconds at the end of `at` halves. Places are in kilometres. */
data class Race(val pace: List<Double>, val rest: Rest? = null) {
    data class Rest(val at: Int, val secs: Double)
    data class Straight(val x0: Double, val x1: Double, val v0: Double, val v1: Double)
    data class Jump(val x: Double, val v: Double, val after: Double)

    val long get() = pace.size / 2.0
    /** When she arrives at x. A rest at x itself comes after that. */
    fun arrive(x: Double): Double {
        val h = x * 2
        return pace.foldIndexed(0.0) { i, t, p -> t + p * min(1.0, max(0.0, h - i)) } + if (rest != null && h > rest.at + 1e-9) rest.secs else 0.0
    }
    val average get() = arrive(long) / long
    /** The kilometre that begins at x. */
    fun kilometre(x: Double) = arrive(x + 1) - arrive(x)
    /** The function `kilometre`, cut into straight pieces. `v0` and `v1` are the values that the ends are approached with from inside. */
    fun pieces() = List((2 * (long - 1)).toInt()) { i ->
        val x0 = i / 2.0
        val p = kilometre(x0 + 1 / 8.0)
        val q = kilometre(x0 + 3 / 8.0)
        Straight(x0, x0 + .5, p - (q - p) / 2, q + (q - p) / 2)
    }
    /** A place where a kilometre begins that takes exactly v, or null if there is none. */
    fun find(v: Double): Double? {
        for ((x0, x1, v0, v1) in pieces()) {
            if (same(kilometre(x0), v)) return x0
            if (same(v0, v) && same(v1, v)) return (x0 + x1) / 2
            if ((v0 - v) * (v1 - v) < 0 && !same(v0, v) && !same(v1, v)) return x0 + (v - v0) / (v1 - v0) * (x1 - x0)
        }
        return (long - 1).takeIf { same(kilometre(it), v) }
    }
    /** Where the time of the window jumps. It has the value `v` there, and just to the right it comes from `after`. */
    fun jumps() = pieces().map { Jump(it.x0, kilometre(it.x0), it.v0) }.filter { !same(it.v, it.after) }
}

fun same(a: Double, b: Double) = abs(a - b) < 1e-7
/** Rounded as JavaScript does it, a half upwards. */
private fun whole(x: Double) = floor(x + .5)
fun fixed(x: Double, digits: Int): String = java.math.BigDecimal(x).setScale(digits, java.math.RoundingMode.HALF_UP).toPlainString()
/** 4:48, or 5:02.4 where it does not come out in seconds. */
fun clock(s: Double): String {
    val t = whole(s * 10) / 10
    val m = floor(t / 60 + 1e-9)
    val rest = t - m * 60
    return "${m.toInt()}:" + if (same(rest, round(rest))) "${round(rest).toInt()}".padStart(2, '0') else fixed(rest, 1).padStart(4, '0')
}
fun told(s: Double) = (if (same(s * 10, round(s * 10))) "" else "about ") + clock(s)
/** 0.50, or "about 0.64" where the place does not end with the hundredths. Near a half kilometre it gets as many digits as it takes to stay on its side of it. */
fun spot(x: Double): String {
    if (same(x * 100, round(x * 100))) return fixed(x, 2)
    var n = 2
    while (n < 9 && (2 * fixed(x, n).toDouble()) % 1 == 0.0) n++
    return "about ${fixed(x, n)}"
}
