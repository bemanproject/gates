-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates
import Lean.DocString
import Lean.Elab.Command

open Lean

-- Only report documented theorems from the gates library.
run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Gates).isPrefixOf mod do continue
    for decl in data.constants do
      unless decl.isTheorem do continue
      if let some doc ← findDocString? env decl.name then
        IO.println s!"Lean Proved: {doc.trimAscii}"
