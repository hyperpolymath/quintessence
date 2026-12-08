# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The engine
# encoded every :crypto.hash/2 as SHA-256.
#
# expect-exit: 1
# expect: [Q-207]
# expect: the call `:crypto.hash/2`

defmodule Falsify.Md5 do
  use Quintessence.Face, layer: :a
  # An MD5 digest is 16 bytes, so this @post is FALSE for every input.
  @post spec(byte_size(result) == 32)
  def digest(data), do: :crypto.hash(:md5, data)
end
