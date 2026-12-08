# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Falsifier of hole H6 (docs/plan/ULTRAPLAN.adoc). At b676f61, with
# --no-mutation, this file gave VERIFIED and exit 0: a false proof. The engine
# encoded the pipeline with an invented fact about its sum.
#
# expect-exit: 1
# expect: [Q-207]
# expect: the call `Enum.reduce/3`

defmodule Falsify.Reduce do
  use Quintessence.Face, layer: :a
  @pre spec(byte_size(a) == 32 and byte_size(b) == 32)
  @post spec(result <= 256)
  def s(a, b) do
    a
    |> :binary.bin_to_list()
    |> Enum.zip(:binary.bin_to_list(b))
    |> Enum.reduce(0, fn {x, y}, acc -> acc + x + y end)
  end
end
