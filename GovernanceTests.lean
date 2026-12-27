import Percolator.GovernanceModule
import DecisionGov.Replay
open DecisionGov DecisionGov.Replay

example (p : LeanSVM.Ptr) (s : LeanSVM.SvmState) :
    Percolator.GovernanceModule.entrypoint p s = LeanSVM.SolanaM.runEntry (Adapter.entrypoint p) s := rfl

#guard publishable 2 3 0 7 0 10000 1 2
#guard publishable 2 3 2 7 0 0 1 2
#guard !publishable 2 3 3 7 0 0 1 2
#guard !publishable 2 3 0 7 0 10001 1 2
#guard revocable 2 3 8 1 0 7 7 10 11
#guard !revocable 2 3 8 1 0 7 8 10 11
#guard !revocable 2 3 7 1 0 7 7 10 11
#guard !revocable 2 3 8 2 0 7 7 10 11
#guard !revocable 3 3 8 1 0 7 7 10 11
#guard !revocable 2 3 8 1 0 7 7 11 11

private def requestFor (action : ByteArray) : Request :=
  { action, tx := F.transactionData.extract 0 334 ++ le action.size 4 ++ action ++ zeros 4 }

def main : IO Unit := do
  let add := requestFor (le 0 1 ++ F.target ++ le 500 ++ le 20000 ++ le 2 1 ++ F.program)
  let rate := requestFor (le 2 1 ++ zeros 32 ++ le 8000 ++ le 20000)
  for r in [add,rate] do
    let (code,data) := execute r
    unless code == 0 && (Wire.decode data).isSome do throw (IO.userError "new action failed")
  let (_,prior) := execute {}
  let revoke := requestFor (le 3 1 ++ F.output ++ le 7 ++ le 20000)
  let valid := { revoke with receipt := prior, market := changed F.futarchyData 8 (le 8 4) }
  let (code,vetoed) := execute valid
  unless code == 0 && vetoed == prior.set! 4 2 do throw (IO.userError "veto altered receipt")
  let invalidRequests := [
    {add with action := flip add.action 49}, {add with action := flip add.action 50},
    {add with tx := flip add.tx 420}, {add with tx := flip add.tx 334},
    requestFor (add.action.set! 49 3), requestFor (rate.action.set! 1 1),
    requestFor (rate.action.set! 0 4), requestFor (rate.action.set! 0 0),
    {valid with receipt := vetoed}, {valid with receipt := flip prior 8},
    {valid with receipt := flip prior 40}, {valid with market := F.futarchyData},
    {valid with slot := 20000}, {valid with receipt := zeros 144},
    {valid with market := valid.market.set! 52 3},
    {valid with action := flip valid.action 1, tx := flip valid.tx 339} ]
  for bad in invalidRequests do
    let (err,after) := execute bad
    unless err != 0 && after == bad.receipt do throw (IO.userError "unexpected write on refusal")
  IO.println s!"PASS  add, rate, veto and {invalidRequests.length} rejected inputs with unchanged receipts"
