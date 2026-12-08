# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The parser
# read (x; x + 1) as x: it stopped at the `;` and skipped the missing `)`.
#
# expect-exit: 1
# expect: [Q-207]
# expect: `x` where `)` should be

defmodule Falsify.SemicolonBlock do
  use Quintessence.Face, layer: :a
  # `(a; b)` is a block whose value is `b`: f(5) is 6, not 5.
  @post spec(result == x)
  def f(x), do: (x; x + 1)
end
