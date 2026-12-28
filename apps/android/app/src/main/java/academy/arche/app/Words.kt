package academy.arche.app

import android.graphics.DashPathEffect
import android.graphics.Paint
import android.graphics.Path
import android.graphics.RectF
import androidx.compose.foundation.Canvas
import androidx.compose.foundation.layout.Spacer
import androidx.compose.foundation.layout.fillMaxSize
import androidx.compose.foundation.layout.fillMaxWidth
import androidx.compose.foundation.layout.height
import androidx.compose.foundation.layout.BoxWithConstraints
import androidx.compose.foundation.text.InlineTextContent
import androidx.compose.foundation.text.appendInlineContent
import androidx.compose.material3.Text
import androidx.compose.runtime.Composable
import androidx.compose.runtime.getValue
import androidx.compose.runtime.mutableStateOf
import androidx.compose.runtime.remember
import androidx.compose.runtime.setValue
import androidx.compose.runtime.staticCompositionLocalOf
import androidx.compose.ui.Modifier
import androidx.compose.ui.draw.drawBehind
import androidx.compose.ui.geometry.Offset
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.PathEffect
import androidx.compose.ui.graphics.StrokeCap
import androidx.compose.ui.graphics.drawscope.DrawScope
import androidx.compose.ui.graphics.nativeCanvas
import androidx.compose.ui.graphics.toArgb
import androidx.compose.ui.platform.LocalDensity
import androidx.compose.ui.semantics.contentDescription
import androidx.compose.ui.semantics.semantics
import androidx.compose.ui.text.AnnotatedString
import androidx.compose.ui.text.LinkAnnotation
import androidx.compose.ui.text.Placeholder
import androidx.compose.ui.text.PlaceholderVerticalAlign
import androidx.compose.ui.text.SpanStyle
import androidx.compose.ui.text.TextLayoutResult
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.buildAnnotatedString
import androidx.compose.ui.text.font.FontStyle
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.style.TextDecoration
import androidx.compose.ui.text.withLink
import androidx.compose.ui.text.withStyle
import androidx.compose.ui.unit.dp
import androidx.compose.ui.unit.em
import kotlin.math.min

val LocalFormulas = staticCompositionLocalOf<List<Formula>> { emptyList() }
const val SITE = "https://www.arche.academy"
/** The signs of the formulas are a little larger than the text, as on the site. */
private const val LARGER = 1.04f

/** Draws a piece of a formula with the left end of its box at `x` and its top at `y`. `em` is in pixels. */
fun DrawScope.piece(p: Piece, faces: Faces, em: Float, x: Float, y: Float, color: Color) = with(drawContext.canvas.nativeCanvas) {
    val paint = Paint(Paint.ANTI_ALIAS_FLAG or Paint.SUBPIXEL_TEXT_FLAG).apply { this.color = color.toArgb() }
    for (i in p.items) when (i) {
        is Sign -> {
            paint.typeface = faces.face(i.font)
            paint.textSize = i.size * em
            paint.style = Paint.Style.FILL
            drawText(i.sign, x + i.x * em, y + i.y * em, paint)
        }
        is Line -> {
            val t = maxOf(i.thickness * em, 1f)
            paint.style = Paint.Style.FILL
            drawRect(x + i.x * em, y + i.y * em - t / 2, x + (i.x + i.width) * em, y + i.y * em + t / 2, paint)
        }
        is Outline -> {
            paint.style = if (i.filled) Paint.Style.FILL else Paint.Style.STROKE
            paint.strokeWidth = .04f * em
            save()
            translate(x + i.x * em, y + i.y * em)
            drawPath(i.path.toPath(em), paint)
            restore()
        }
    }
}

fun List<Any>.toPath(scale: Float = 1f) = Path().also { path ->
    var at = 0
    fun n() = (this[at++] as Float) * scale
    while (at < size) when (val c = this[at++]) {
        "M" -> path.moveTo(n(), n())
        "L" -> path.lineTo(n(), n())
        "Q" -> path.quadTo(n(), n(), n(), n())
        "C" -> path.cubicTo(n(), n(), n(), n(), n(), n())
        "Z" -> path.close()
        else -> error("$c in a path")
    }
}

/** Where a paragraph points at its notes in the margin: the tops of the lines with a dotted underline, from the top of the paragraph. */
class Cues { var tops: List<Int> = emptyList() }

private const val CUE = "cue"
/** Text with formulas in it. Between the pieces of a long formula a line may end. */
@Composable
fun Words(runs: List<Run>, style: TextStyle, modifier: Modifier = Modifier, cues: Cues? = null) {
    val formulas = LocalFormulas.current
    val faces = LocalFaces.current
    val color = style.color
    val (text, inline) = remember(runs, style) {
        val inline = HashMap<String, InlineTextContent>()
        var cue = 0
        var before = false
        buildAnnotatedString {
            for (r in runs) {
                if (r.cue && !before) cue++
                before = r.cue
                if (r.cue) pushStringAnnotation(CUE, "$cue")
                val say: AnnotatedString.Builder.() -> Unit = {
                    withStyle(
                        SpanStyle(
                            fontStyle = if (r.italic) FontStyle.Italic else null, fontWeight = if (r.bold) FontWeight.SemiBold else null,
                            color = if (r.lead) Ink.canopy else Color.Unspecified, fontSize = if (r.small) .85.em else androidx.compose.ui.unit.TextUnit.Unspecified,
                        ),
                    ) {
                        if (r.text != null) append(r.text) else {
                            val f = formulas[r.formula]
                            f.pieces.forEachIndexed { i, p ->
                                val key = "${r.formula}.$i"
                                val above = f.height * LARGER
                                inline[key] = InlineTextContent(Placeholder(((if (i == f.pieces.lastIndex) p.ends else p.width) * LARGER).em, above.em, PlaceholderVerticalAlign.AboveBaseline)) {
                                    Canvas(Modifier.fillMaxSize()) { piece(p, faces, size.height / f.height, 0f, 0f, color) }
                                }
                                // The first piece is read aloud for all. A line may end at the empty space after a piece.
                                appendInlineContent(key, if (i == 0) f.says else "·")
                                if (i < f.pieces.lastIndex) append('\u200B')
                            }
                        }
                    }
                }
                if (r.link != null) withLink(LinkAnnotation.Url(if (r.link.startsWith("/")) SITE + r.link else r.link)) { withStyle(SpanStyle(textDecoration = TextDecoration.Underline)) { say() } } else say()
                if (r.cue) pop()
            }
        } to inline
    }
    var laid by remember { mutableStateOf<TextLayoutResult?>(null) }
    val marked = remember(text) { text.getStringAnnotations(CUE, 0, text.length) }
    Text(
        text, style = style, inlineContent = inline,
        modifier = if (marked.isEmpty()) modifier else modifier.drawBehind {
            val t = laid ?: return@drawBehind
            for (m in marked) for (line in t.getLineForOffset(m.start)..t.getLineForOffset(m.end - 1)) {
                val from = if (line == t.getLineForOffset(m.start)) t.getHorizontalPosition(m.start, true) else t.getLineLeft(line)
                val to = if (line == t.getLineForOffset(m.end - 1)) t.getHorizontalPosition(m.end, true).let { if (it <= from) t.getLineRight(line) else it } else t.getLineRight(line)
                val y = t.getLineBaseline(line) + 5.5.dp.toPx()
                drawLine(Ink.moss, Offset(from, y), Offset(to, y), 1.6.dp.toPx(), StrokeCap.Round, PathEffect.dashPathEffect(floatArrayOf(.1f, 3.6.dp.toPx())))
            }
        },
        onTextLayout = {
            laid = it
            cues?.tops = marked.distinctBy { m -> m.item }.map { m -> it.getLineTop(it.getLineForOffset(m.start)).toInt() }
        },
    )
}

/** A formula on lines of its own, in the middle. A long one is broken between its pieces, and the later lines are moved in. */
@Composable
fun Shown(f: Formula, style: TextStyle, modifier: Modifier = Modifier) {
    val faces = LocalFaces.current
    BoxWithConstraints(modifier.fillMaxWidth()) {
        val em = with(LocalDensity.current) { style.fontSize.toPx() } * LARGER * 1.04f
        val room = constraints.maxWidth / em
        val lines = remember(f, room) {
            val lines = mutableListOf(mutableListOf<Piece>())
            for (p in f.pieces) {
                if (lines.last().isNotEmpty() && lines.last().sumOf { it.width.toDouble() } + p.ends + (if (lines.size > 1) 2 else 0) > room) lines += mutableListOf<Piece>()
                lines.last() += p
            }
            lines
        }
        fun width(l: List<Piece>) = l.dropLast(1).sumOf { it.width.toDouble() }.toFloat() + l.last().ends
        val broken = lines.size > 1
        val widest = lines.withIndex().maxOf { (i, l) -> width(l) + if (i > 0) 2 else 0 }
        // Only a single piece that is wider than the page makes the formula smaller.
        val scale = em * min(1f, room / widest)
        val each = f.height + f.depth
        val step = each + .45f
        val height = scale * (step * (lines.size - 1) + each)
        Spacer(
            Modifier.fillMaxWidth().height(with(LocalDensity.current) { height.toDp() }).semantics { contentDescription = f.says }.drawBehind {
                lines.forEachIndexed { n, l ->
                    var x = (size.width - (if (broken) widest else width(l)) * scale) / 2 + if (n > 0) 2 * scale else 0f
                    for (p in l) { piece(p, faces, scale, x, n * step * scale, style.color); x += p.width * scale }
                }
            },
        )
    }
}

/** The shapes of a still figure, over the whole width that it is given. */
@Composable
fun Shapes(f: Figure, modifier: Modifier) {
    val faces = LocalFaces.current
    Canvas(modifier.semantics { if (f.says.isNotEmpty()) contentDescription = f.says }) {
        val k = size.width / f.width
        with(drawContext.canvas.nativeCanvas) {
            save()
            scale(k, k)
            for (s in f.shapes) {
                val path = s.path?.toPath() ?: Path().apply {
                    s.oval?.let { (x, y, a, b) -> addOval(RectF(x - a, y - b, x + a, y + b), Path.Direction.CW) }
                    s.rect?.let { (x, y, w, h) -> addRect(x, y, x + w, y + h, Path.Direction.CW) }
                }
                if (s.evenOdd) path.fillType = Path.FillType.EVEN_ODD
                val paint = Paint(Paint.ANTI_ALIAS_FLAG or Paint.SUBPIXEL_TEXT_FLAG)
                if (s.fill != null) {
                    paint.color = Ink.named(s.fill).toArgb()
                    if (s.text != null) {
                        val (x, y) = s.at!!
                        paint.typeface = faces.face(if (s.italic) "Italic" else if (s.bold) "SemiBold" else "Regular")
                        paint.textSize = s.size
                        paint.textAlign = when (s.align) { "middle" -> Paint.Align.CENTER; "end" -> Paint.Align.RIGHT; else -> Paint.Align.LEFT }
                        drawText(s.text, x, y, paint)
                    } else drawPath(path, paint)
                }
                if (s.stroke != null) {
                    paint.color = Ink.named(s.stroke).toArgb()
                    paint.style = Paint.Style.STROKE
                    paint.strokeWidth = s.width
                    if (s.round) { paint.strokeCap = Paint.Cap.ROUND; paint.strokeJoin = Paint.Join.ROUND }
                    if (s.dash != null) paint.pathEffect = DashPathEffect(s.dash, 0f)
                    drawPath(path, paint)
                }
            }
            restore()
        }
    }
}
