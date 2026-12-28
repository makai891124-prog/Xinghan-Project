import FifteenContactPrice

namespace Xinghan.Marked.Contact.Fault

/-- All randomness of a fixed-list protocol, including the channel,
    may be absorbed in the decoder, provided it sees only the true bit string. -/
structure FixedTape where
  script : List Kind
  read : List Bool → Kind
  size : script.length ≤ 5

def winnings : List FixedTape → Nat
  | [] => 0
  | r::rs => sum (fun x => hit (r.read (word r.script x)) x) + winnings rs

theorem wall (rs : List FixedTape) : winnings rs ≤ 8*rs.length := by
  induction rs with
  | nil => simp [winnings]
  | cons r rs ih =>
    have := ceiling r.script r.read
    have m := r.size
    rw [winnings,List.length_cons]
    omega

theorem beats {ss i j} (m : Tree.Marginal ss i j Tree.probe)
    (bound : 15*i+27*j < 3*ss.length) (rs : List FixedTape) (same : rs.length=ss.length) :
    winnings rs < 11*ss.length - Tree.errors ss := by
  have := wall rs
  have := Tree.guarded m
  omega

end Xinghan.Marked.Contact.Fault
