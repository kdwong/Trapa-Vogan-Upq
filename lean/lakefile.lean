import Lake
open Lake DSL

package upq

require LanglandsLean from "vendor/ABPTV"

lean_lib SharedGK where
  srcDir := "vendor" / "FPP"

lean_lib AlgebraicFPP where
  srcDir := "vendor" / "FPP"

lean_lib ClassicalFPP where
  srcDir := "vendor" / "FPP"

@[default_target]
lean_lib Upq
