# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# Control for hole H6 (docs/plan/ULTRAPLAN.adoc): module-level forms the
# parser reads, so Layer A does not refuse the module for them. Options of
# `import` and `alias`, `require`, and typespecs over several lines.
#
# expect-exit: 0
# expect: Exit=0
# expect: Control.ModuleHeader_f_vc_post_0  z3=unsat  cvc5=unsat

defmodule Control.ModuleHeader do
  use Quintessence.Face, layer: :a
  import Bitwise, only: [band: 2]
  require Logger
  alias Control.ModuleHeader, as: Header

  @type t ::
          :a
          | :b

  @spec f(integer) :: integer
  @post spec(result == x + 1)
  def f(x), do: x + 1
end
