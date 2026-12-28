#!/usr/bin/env bash
# Drives the app on whatever `adb` reaches and leaves pictures in $1. Then once more without a connection.
#   ./gradlew assembleDebug && ./try.sh shots
set -euo pipefail
out=${1:?where the pictures go}; slow=${SLOW:-1}
mkdir -p "$out"
app=academy.arche.app
shot() { adb exec-out screencap -p > "$out/$1.png"; }
rest() { sleep $(($1 * slow)); }
# Touches what carries this name, wherever the bar puts it.
tab() {
  adb shell uiautomator dump /sdcard/w.xml > /dev/null
  local b
  b=$(adb shell cat /sdcard/w.xml | grep -oE "content-desc=\"$1\"[^>]*bounds=\"[^\"]*\"" | grep -oE '\[[0-9]+,[0-9]+\]\[[0-9]+,[0-9]+\]' | head -1 | tr -c '0-9\n' ' ')
  [ -n "$b" ] || { echo "no tab $1"; return 1; }
  read -r x1 y1 x2 y2 <<< "$b"
  adb shell input tap $(((x1 + x2) / 2)) $(((y1 + y2) / 2))
}

adb install -r app/build/outputs/apk/debug/app-debug.apk
adb shell am start -W -n $app/.MainActivity
rest 15; shot 1-today
tab Library; rest 8; shot 2-library
tab Next; rest 8; shot 3-next
tab Find; rest 8; shot 4-find
adb shell am start -a android.intent.action.VIEW -d "${SITE:-https://www.arche.academy}/read/dev.grp.cosets.lagrange.equal-cosets" $app
# The service worker keeps a page after six seconds on it.
rest 20; shot 5-reading-from-a-link
tab Desk; rest 8; shot 6-desk

adb shell am force-stop $app
adb shell cmd connectivity airplane-mode enable
rest 3
adb shell am start -W -a android.intent.action.VIEW -d "${SITE:-https://www.arche.academy}/read/dev.grp.cosets.lagrange.equal-cosets" $app
rest 8; shot 7-reading-without-connection
tab Desk; rest 5; shot 8-desk-without-connection
adb shell cmd connectivity airplane-mode disable
adb logcat -d -b crash | grep -F "$app" && exit 1 || echo "no crash"
