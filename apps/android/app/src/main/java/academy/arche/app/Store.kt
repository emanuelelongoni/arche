package academy.arche.app

import android.content.Context
import androidx.compose.runtime.mutableStateMapOf
import androidx.compose.runtime.staticCompositionLocalOf

/** What the reader wrote and answered, on this device only. */
class Store(context: Context) {
    private val kept = context.getSharedPreferences("reader", Context.MODE_PRIVATE)
    private val now = mutableStateMapOf<String, String>().apply { for ((k, v) in kept.all) if (v is String) put(k, v) }
    operator fun get(key: String) = now[key].orEmpty()
    operator fun set(key: String, value: String) {
        now[key] = value
        kept.edit().putString(key, value).apply()
    }
}
val LocalStore = staticCompositionLocalOf<Store> { error("no store") }
