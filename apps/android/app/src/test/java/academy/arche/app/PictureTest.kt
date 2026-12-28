package academy.arche.app

import android.graphics.Bitmap
import androidx.compose.foundation.lazy.LazyListState
import androidx.compose.ui.graphics.asAndroidBitmap
import androidx.compose.ui.test.captureToImage
import androidx.compose.ui.test.hasContentDescription
import androidx.compose.ui.test.hasSetTextAction
import androidx.compose.ui.test.junit4.createComposeRule
import androidx.compose.ui.test.onAllNodesWithText
import androidx.compose.ui.test.onFirst
import androidx.compose.ui.test.onNodeWithText
import androidx.compose.ui.test.onRoot
import androidx.compose.ui.test.performClick
import androidx.compose.ui.test.performScrollTo
import androidx.compose.ui.test.performSemanticsAction
import androidx.compose.ui.test.performTextInput
import androidx.compose.ui.semantics.SemanticsActions
import androidx.test.core.app.ApplicationProvider
import org.junit.Rule
import org.junit.Test
import org.junit.runner.RunWith
import org.robolectric.RobolectricTestRunner
import org.robolectric.annotation.Config
import org.robolectric.annotation.GraphicsMode
import java.io.File

/** Draws the whole reading, as a phone and as a tablet show it, into `shots`, and answers some of its questions. */
@RunWith(RobolectricTestRunner::class)
@GraphicsMode(GraphicsMode.Mode.NATIVE)
class PictureTest {
    @get:Rule val rule = createComposeRule()
    private val reading by lazy { ApplicationProvider.getApplicationContext<android.content.Context>().assets.pack("kilometre-nobody-ran") }

    private fun shot(name: String) {
        rule.waitForIdle()
        val file = File(System.getProperty("shots"), "$name.png").apply { parentFile!!.mkdirs() }
        file.outputStream().use { rule.onRoot().captureToImage().asAndroidBitmap().compress(Bitmap.CompressFormat.PNG, 100, it) }
    }
    private fun all(name: String) {
        val list = LazyListState()
        rule.setContent { Surroundings(reading) { Page(reading, list) } }
        for (i in reading.parts().indices) {
            rule.runOnIdle { kotlinx.coroutines.runBlocking { list.scrollToItem(i) } }
            shot("$name-$i")
        }
    }
    @Config(sdk = [36], qualifiers = "w390dp-h3400dp-xhdpi") @Test fun phone() = all("phone")
    @Config(sdk = [36], qualifiers = "w1180dp-h2600dp-mdpi") @Test fun tablet() = all("tablet")
}
