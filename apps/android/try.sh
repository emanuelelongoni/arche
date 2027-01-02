#!/usr/bin/env bash
# Drives the app on whatever `adb` reaches and leaves pictures in $1. Then once more without a connection.
#   ./gradlew assembleDebug && ./try.sh shots
set -euo pipefail
out=${1:?where the pictures go}; slow=${SLOW:-1}
mkdir -p "$out"
app=academy.arche.app
shot() { adb exec-out screencap -p > "$out/$1.png"; }
rest() { sleep $(($1 * slow)); }
# The tabs of a phone held upright: five of one width, 40 dp above the strip of the system, which has 24. (`uiautomator` would
# wait for the page to come to rest, and the page of the day may never do so.)
read -r width height <<< "$(adb shell wm size | grep -oE '[0-9]+x[0-9]+' | tail -1 | tr x ' ')"
dp=$(adb shell wm density | grep -oE '[0-9]+' | tail -1)
tab() { adb shell input tap $((width * (2 * $1 - 1) / 10)) $((height - 64 * dp / 160)); }

# A phone just started has no network for a while.
for _ in $(seq 30); do adb shell dumpsys connectivity 2> /dev/null | grep "VALIDATED" > /dev/null && break; sleep 2; done
adb install -r app/build/outputs/apk/debug/app-debug.apk
adb shell am start -W -n $app/.MainActivity
rest 15; shot 1-today
tab 2; rest 8; shot 2-library
tab 3; rest 8; shot 3-next
tab 4; rest 8; shot 4-find
adb shell am start -a android.intent.action.VIEW -d "${SITE:-https://www.arche.academy}/read/dev.grp.cosets.lagrange.equal-cosets" $app
# The service worker keeps a page after six seconds on it.
rest 20; shot 5-reading-from-a-link
tab 5; rest 8; shot 6-desk

adb shell am force-stop $app
adb shell cmd connectivity airplane-mode enable
rest 3
adb shell am start -W -a android.intent.action.VIEW -d "${SITE:-https://www.arche.academy}/read/dev.grp.cosets.lagrange.equal-cosets" $app
rest 8; shot 7-reading-without-connection
tab 5; rest 5; shot 8-desk-without-connection
adb shell cmd connectivity airplane-mode disable
adb logcat -d -b crash | grep -F "$app" && exit 1 || echo "no crash"
