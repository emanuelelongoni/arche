#!/bin/sh
# Opens the desk with a double click in the Finder. The window that appears belongs to it: closing it closes the desk.
cd "$(dirname "$0")" && PATH="/opt/homebrew/bin:/usr/local/bin:$PATH" exec node desk.mjs
