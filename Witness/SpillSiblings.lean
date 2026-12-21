import LeanSVM.Compiler.SpillTransfer
open LeanSVM.Compiler LeanSVM.Compiler.SpillTransfer
-- #110 siblings of `callerBox .hdrSafe + ixBound`: which neighbouring pairs still fall to `.unknown`?
def cb (z : BoxZone) := SpillVal.callerBox true 10040 z
def ix := SpillVal.ixBound 36 1 0 56
#eval s!"hdrSafe+ixBound           {repr (spillBinTransfer .add64 (cb .hdrSafe) ix)}"
#eval s!"ixBound+hdrSafe           {repr (spillBinTransfer .add64 ix (cb .hdrSafe))}"
#eval s!"hdrSafe+ixBound(stride 8) {repr (spillBinTransfer .add64 (cb .hdrSafe) (.ixBound 36 8 0 56))}"
#eval s!"hdrSafe+ixBound mul-scaled {repr (spillBinTransfer .add64 (cb .hdrSafe) (spillBinTransfer .mul64 ix (.const 4)))}"
#eval s!"any+ixBound               {repr (spillBinTransfer .add64 (cb .any) ix)}"
#eval s!"hdrSafe+ixBound sub64     {repr (spillBinTransfer .sub64 (cb .hdrSafe) ix)}"
#eval s!"hdrSafe+modRange          {repr (spillBinTransfer .add64 (cb .hdrSafe) (.modRange 1 5))}"
#eval s!"hdrSafe - const           {repr (spillBinTransfer .sub64 (cb .hdrSafe) (.const 8))}"
#eval s!"hdrSafe+ixBound neg lo    {repr (spillBinTransfer .add64 (cb .hdrSafe) (.ixBound 36 1 (-1) 56))}"
#eval s!"hdrSafe+ixBound h=n-1     {repr (spillBinTransfer .add64 (cb .hdrSafe) (.ixBound 36 1 0 10039))}"
#eval s!"hdrSafe+ixBound h=n       {repr (spillBinTransfer .add64 (cb .hdrSafe) (.ixBound 36 1 0 10040))}"
#eval s!"belowAcc+ixBound          {repr (spillBinTransfer .add64 (cb .belowAcc) ix)}"
#eval s!"ixBound+belowAcc          {repr (spillBinTransfer .add64 ix (cb .belowAcc))}"
#eval s!"belowAcc+range            {repr (spillBinTransfer .add64 (cb .belowAcc) (.range 0 56))}"
#eval s!"belowAcc+const            {repr (spillBinTransfer .add64 (cb .belowAcc) (.const 8))}"
#eval s!"hdrSafe+range             {repr (spillBinTransfer .add64 (cb .hdrSafe) (.range 0 56))}"
#eval s!"hdrSafe+accWalkStride     {repr (spillBinTransfer .add64 (cb .hdrSafe) (.accWalkStride true))}"
#eval s!"dirty hdrSafe+ixBound     {repr (spillBinTransfer .add64 (.callerBox false 64 .hdrSafe) ix)}"
