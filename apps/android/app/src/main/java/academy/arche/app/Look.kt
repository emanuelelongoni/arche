package academy.arche.app

import android.content.Context
import android.graphics.Typeface
import androidx.compose.runtime.staticCompositionLocalOf
import androidx.compose.ui.graphics.Color
import androidx.compose.ui.graphics.compositeOver
import androidx.compose.ui.text.TextStyle
import androidx.compose.ui.text.font.Font
import androidx.compose.ui.text.font.FontFamily
import androidx.compose.ui.text.font.FontStyle
import androidx.compose.ui.text.font.FontWeight
import androidx.compose.ui.text.style.LineBreak
import androidx.compose.ui.text.style.LineHeightStyle
import androidx.compose.ui.unit.sp

/** The colours of design/tokens.css, under the same names. */
object Ink {
    val air = Color(0xFFFAFCF7)
    val air2 = Color(0xFFFFFFFF)
    val air3 = Color(0xFFF0F4EA)
    val ink = Color(0xFF15241B)
    val ink3 = Color(0xFF4A6253)
    val ink4 = Color(0xFF7A8E80)
    val moss = Color(0xFF80A26B)
    val mossSoft = Color(0xFFDCE8CC)
    val sage = Color(0xFF6B8A5E)
    val canopy = Color(0xFF4A6B3F)
    val canopyDeep = Color(0xFF2F4527)
    val canopyTint = Color(0xFFDDE7CD)
    val fruit = Color(0xFFDB8A2A)
    val miss = Color(0xFF8B3A2A)
    val other = Color(0xFFB9671A)
    val field = Color(0xFFEEF3E4)
    val rule = Color(0x38213328)
    val proofs = mossSoft.copy(alpha = .62f).compositeOver(air)
    private val names = mapOf(
        "air" to air, "air-2" to air2, "air-3" to air3, "ink" to ink, "ink-3" to ink3, "ink-4" to ink4, "moss" to moss, "moss-soft" to mossSoft, "sage" to sage,
        "canopy" to canopy, "canopy-deep" to canopyDeep, "canopy-tint" to canopyTint, "fruit" to fruit, "miss" to miss, "other" to other, "field" to field,
        "rule-strong" to rule, "proofs" to proofs,
    )
    fun named(name: String) = names[name] ?: error("No colour is called $name")
}

class Faces(private val context: Context) {
    private fun font(name: String, weight: FontWeight, style: FontStyle = FontStyle.Normal) = Font("fonts/$name.ttf", context.assets, weight, style)
    val text = FontFamily(font("Regular", FontWeight.Normal), font("SemiBold", FontWeight.SemiBold), font("Italic", FontWeight.Normal, FontStyle.Italic))
    val title = FontFamily(font("TitleItalic", FontWeight.Normal, FontStyle.Italic))
    private val faces = HashMap<String, Typeface>()
    /** A typeface for the signs of a formula or a figure, by the name of its file. */
    fun face(name: String) = faces.getOrPut(name) { Typeface.createFromAsset(context.assets, "fonts/$name.ttf") }
}
val LocalFaces = staticCompositionLocalOf<Faces> { error("no typefaces") }

private val centred = LineHeightStyle(LineHeightStyle.Alignment.Center, LineHeightStyle.Trim.None)
fun Faces.body(size: Float = 18f, line: Float = 29.2f, color: Color = Ink.ink) =
    TextStyle(color = color, fontFamily = text, fontSize = size.sp, lineHeight = line.sp, lineBreak = LineBreak.Paragraph, lineHeightStyle = centred)
fun Faces.title(size: Float, line: Float = size * 1.2f, color: Color = Ink.ink) =
    TextStyle(color = color, fontFamily = title, fontStyle = FontStyle.Italic, fontSize = size.sp, lineHeight = line.sp, letterSpacing = (-.3).sp, lineBreak = LineBreak.Heading, lineHeightStyle = centred)
