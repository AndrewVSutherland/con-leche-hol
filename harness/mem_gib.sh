#!/bin/sh
# mem_gib.sh : prints the usable memory in whole GiB = min(MemTotal, cgroup limit if numeric). Used for job caps (4 GiB per HOL job).
kb=$(awk '/^MemTotal:/{print $2}' /proc/meminfo)
b=$((kb * 1024))
for f in /sys/fs/cgroup/memory.max /sys/fs/cgroup/memory/memory.limit_in_bytes; do
  if [ -r "$f" ]; then v=$(cat "$f" 2>/dev/null); case "$v" in ''|*[!0-9]*) ;; *) [ "$v" -lt "$b" ] 2>/dev/null && b=$v;; esac; fi
done
echo $((b / 1073741824))
