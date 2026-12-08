# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The
# non-interference check varied only one confidential parameter (b) and held
# the other (a) fixed.
#
# expect-exit: 1
# expect: [Q-206]
# expect: confidential parameters `a`, `b` flow to public return

defmodule Falsify.TiniTwo do
  use Quintessence.Face, layer: :a
  @secret [a: :confidential, b: :confidential, p: :public]
  def f(a, b, p), do: a + p
end
