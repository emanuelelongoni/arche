package academy.arche.app

import android.graphics.Color
import android.os.Bundle
import androidx.activity.ComponentActivity
import androidx.activity.SystemBarStyle
import androidx.activity.compose.setContent
import androidx.activity.enableEdgeToEdge
import androidx.compose.runtime.Composable
import androidx.compose.runtime.CompositionLocalProvider
import androidx.compose.runtime.remember
import androidx.compose.ui.platform.LocalContext

class MainActivity : ComponentActivity() {
    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)
        enableEdgeToEdge(SystemBarStyle.light(Color.TRANSPARENT, Color.TRANSPARENT), SystemBarStyle.light(Color.TRANSPARENT, Color.TRANSPARENT))
        setContent {
            val reading = remember { assets.pack("kilometre-nobody-ran") }
            Surroundings(reading) { Page(reading) }
        }
    }
}

/** What every part of a page can ask for. */
@Composable
fun Surroundings(reading: Reading, inside: @Composable () -> Unit) {
    val context = LocalContext.current
    CompositionLocalProvider(
        LocalFaces provides remember { Faces(context) }, LocalStore provides remember { Store(context) }, LocalFormulas provides reading.formulas, content = inside,
    )
}
