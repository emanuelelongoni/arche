plugins { id("com.android.application") }

// Another site to show, for tests: ./gradlew assembleDebug -Parche.site=http://localhost:3177
val site = (findProperty("arche.site") as String?) ?: "https://www.arche.academy"

android {
    namespace = "academy.arche.app"
    compileSdk = 36
    defaultConfig {
        applicationId = "academy.arche.app"
        minSdk = 28
        targetSdk = 36
        versionCode = 1
        versionName = "0.1"
        buildConfigField("String", "SITE", "\"$site\"")
    }
    buildFeatures { buildConfig = true }
    buildTypes {
        release { isMinifyEnabled = true; isShrinkResources = true; proguardFiles(getDefaultProguardFile("proguard-android-optimize.txt")) }
    }
    // What both apps put into the pages.
    sourceSets["main"].assets.directories.add("../../shared")
}

dependencies {
    implementation("androidx.activity:activity:1.13.1")
    implementation("androidx.webkit:webkit:1.18.0")
    implementation("com.google.android.material:material:1.14.0")
}
