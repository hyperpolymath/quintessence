# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. On the BEAM
# div(-1, 2) is 0 (it truncates); the engine encoded div as the SMT-LIB div,
# which gives -1.
#
# expect-exit: 1
# expect: [Q-501]
# expect: Contract `@post` refuted on `Falsify.Div.d/1`

defmodule Falsify.Div do
  use Quintessence.Face, layer: :a
  @post spec(result * 2 <= x)
  def d(x), do: div(x, 2)
end
