import FifteenLatitudeDecode

/-!
按顶点计数，度量第一位与起始分组的汉明距离。若每圈长度为奇数，原地不动的圈本身给出居中奇圈。任一可行修改至少每圈一处，两极也计成本。
-/
namespace Xinghan.Marked.Latitude

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)

variable {n k : Nat} {i j x y : Fin n} {r t : Fin k} {w : Color} {c : Nat → Fin n}

variable {h : 2≤n} {p q : Site n k → Bool}

def edit (p : Site n k → Bool) (r : Fin k) (i : Fin n) :=
  decide (p (.ring r i) ≠ odd r.val)

def edits (p : Site n k → Bool) (r : Fin k) :=
  (List.finRange n).countP (edit p r)

def cost (p : Site n k → Bool) :=
  (if p .north=true then 0 else 1) + (if p .south=odd k then 0 else 1) +
    ((List.finRange k).map (edits p)).sum

theorem charge_each (h : 2≤n) (o : n%2=1)
    (s : Safe h p q) (r : Fin k) : 1≤edits p r := by
  apply List.one_le_countP_iff.mpr
  apply Classical.byContradiction
  intro m
  have un (i : Fin n) : p (.ring r i) = odd r.val :=
    Classical.byContradiction (fun e => m ⟨i,List.mem_finRange _,decide_eq_true e⟩)
  have u : Meeting.Symmetric (net h k) (Meeting.sides p) := fun _ _ _ => Bool.xor_comm _ _
  have z := (Meeting.no_odd u).mpr ⟨_,safe_iff.mp s⟩
  have t : 0<n := by omega
  have y : n%2=0 := by
    apply z n t (Site.ring r)
    intro i
    have e : Compass.step t i = successor i := by
      apply Fin.ext
      simp only [Compass.step,successor]
      split
      · exact Nat.mod_eq_of_lt (by omega)
      rw [show i.val+1=n by omega,Nat.mod_self]
    rw [e]
    exact ⟨.inl (.rim r i),(Meeting.zero _ _).mpr ((un _).trans (un _).symm)⟩
  omega

theorem enough_per {L : Type} (a : L → Nat) (l : List L) (m : ∀ i, 1≤a i) :
    l.length ≤ (l.map a).sum ∧
    ((l.map a).sum = l.length ↔ ∀ i ∈ l, a i=1) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have z := m i
    simp only [List.length_cons,List.map_cons,List.sum_cons,List.forall_mem_cons,← ih.2]
    omega

theorem lower (o : n%2=1) (s : Safe h p q) : k ≤ cost p := by
  have e := (enough_per _ (List.finRange k) (charge_each h o s)).1
  rw [List.length_finRange] at e
  unfold cost
  omega

theorem full_cost (o : n%2=1) (s : Safe h p q) (l : cost p ≤ k) :
    p .north=true ∧ p .south=odd k ∧ ∀ r, edits p r=1 := by
  obtain ⟨m,z⟩ := enough_per _ (List.finRange k) (charge_each h o s)
  rw [List.length_finRange] at m z
  unfold cost at l
  split at l <;> split at l <;> first | omega | exact ⟨by assumption,by assumption,
    fun _ => z.mp (by omega) _ (List.mem_finRange _)⟩

end Xinghan.Marked.Latitude
