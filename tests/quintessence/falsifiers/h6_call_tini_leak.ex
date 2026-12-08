# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier for the call rule (WP-28, step 2 of hole H6). At b676f61 this file
# failed with a solver error (an undeclared function), not with a proof. Step 1
# refuses the call; step 2 is to check it.
#
# expect-exit: 1
# expect: [Q-207]
# expect: the call `ident/1`

defmodule Falsify.Leak do
  use Quintessence.Face, layer: :a
  @secret [api_key: :confidential, nonce: :public]
  def tag(api_key, nonce), do: ident(api_key) + nonce

  def ident(x), do: x
end
