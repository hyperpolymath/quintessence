# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. On the BEAM
# rem(-1, 2) is -1; the engine encoded rem as the SMT-LIB mod, which is never
# negative.
#
# expect-exit: 1
# expect: [Q-501]
# expect: Contract `@post` refuted on `Falsify.Rem.r/1`

defmodule Falsify.Rem do
  use Quintessence.Face, layer: :a
  @post spec(result >= 0)
  def r(x), do: rem(x, 2)
end
