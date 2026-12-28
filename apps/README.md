# apps

Archē for Android and for iPad and iPhone: a prototype. Each app is a small native program that shows <https://www.arche.academy> under five tabs, so a new text is in it without an update. Why it is built so, and what is missing before a store would take it: [the recommendation](https://claude.ai/artifact/ADbJnPfCu8hMU2pazw6GUt) (private).

| Folder | What it is |
|---|---|
| `shared/` | What both put into the pages: `in-app.js` (hides the name at the top, hands files to the app) and the page shown before anything was ever opened |
| `android/` | One activity in Kotlin. `./gradlew assembleDebug`, then `./try.sh shots` with a device or an emulator |
| `ios/` | SwiftUI and WebKit, for iOS 18 and later. Open `Arche.xcodeproj` in Xcode 26 |

- **Without a connection** the site's own service worker answers (`web/public/sw.js`). WebKit allows one in an app only for the domains named under `WKAppBoundDomains` in `Info.plist`, so the site's domain stands there. Links to anywhere else open in the browser.
- **What is written** is kept by the pages themselves and goes into the account as on the web. The app keeps nothing of its own.
- **Another site**, for tests: `-Parche.site=http://localhost:3177` with `adb reverse tcp:3177 tcp:3177` on Android, `ARCHE_SITE` in the environment on Apple's systems.
- **Tests**: [`app-apple.yml`](../.github/workflows/app-apple.yml) and [`app-android.yml`](../.github/workflows/app-android.yml) build them, drive them on emulated devices against the live site, cut the connection, open them again and keep the pictures. They say nothing about a real pencil.
- **Links to the site** open in the apps only once the site names them in `/.well-known/`, which needs the developer accounts.
