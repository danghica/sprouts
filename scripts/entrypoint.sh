#!/bin/sh
set -eu
umask 077
mkdir -p "${SPROUTS_DATA:-/data}"
chown -R sprouts:sprouts "${SPROUTS_DATA:-/data}"
exec runuser -u sprouts -- /app/sprouts
