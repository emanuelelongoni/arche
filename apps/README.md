# Native apps, set aside

Set aside on 28 December 2026 for a few months, at the owner's wish. Nothing here goes to a store.

The direction that the owner chose: fully native, twice (Kotlin for Android, Swift for Apple), with no web page inside. The accounts wait for the association. The plan: https://claude.ai/artifact/ADbJnPfCu8hMU2pazw6GUt

- `format/` makes one file from a reading of the site: texts, formulas laid out in advance, figures, questions. `npm ci`, then `node pack.mjs <checkout>/web <reading id> <absolute path>.json`.
- `shared/` holds one such file, the typefaces with their licences, and the test cases for the interactive drawing.
- `android/` is a first native app with one reading, "Why is no value skipped?". `./gradlew testDebugUnitTest` draws it into `shots/`. It has run only in these tests, never on a telephone or an emulator. `try.sh` and `app-android.yml` still drive the earlier app around the site.
- `ios/` is still the earlier app around the site. It uses `shared/in-app.js` and `shared/no-connection.html`. The native one was not begun.
