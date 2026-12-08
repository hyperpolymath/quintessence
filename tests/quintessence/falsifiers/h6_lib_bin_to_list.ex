# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The engine
# read :binary.bin_to_list(x) as x.
#
# expect-exit: 1
# expect: [Q-501]
# expect: Contract `@post` refuted on `Falsify.BinToList.f/1`

defmodule Falsify.BinToList do
  use Quintessence.Face, layer: :a
  # :binary.bin_to_list("ab") is [97, 98], not "ab": f("ab") is false.
  @post spec(result == true)
  def f(x) do
    :binary.bin_to_list(x) == x
  end
end
