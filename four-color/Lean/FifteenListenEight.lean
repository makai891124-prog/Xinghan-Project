import FifteenListenExtend

/-!
每一问至多涉及一组。每组答案区分延拓后的 256 种输入，至少八问。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}
variable {x y : State}
open DASFoundations

def digit4 : Q → Nat
  | dark => 0
  | exp i => 1+dots i

def write4 (n : Nat) :=
  if n%4=0 then (0:Q) else exp (trit (n%4-1))

theorem round4 (n : Nat) : digit4 (write4 n)=n%4 := by
  unfold write4
  split
  · exact (show n%4=0 by assumption).symm
  simp only [digit4,trit_has]
  omega

def point (n : Nat) : Vec := ⟨write4 n,write4 (n/4),write4 (n/16),write4 (n/64)⟩
def address (v : Vec) := digit4 v.x0+4*(digit4 v.x1+4*(digit4 v.x2+4*digit4 v.x3))

theorem written {n : Nat} (h : n<256) : address (point n)=n := by
  simp only [address,point,round4]
  omega

def transcript (v : Vec) : List Probe → Nat
  | [] => 0
  | u::us => (ray v u).toNat+2*transcript v us

theorem size (v : Vec) (us : List Probe) : transcript v us < 2^us.length := by
  induction us with
  | nil => simp [transcript]
  | cons u us ih =>
    rw [transcript,List.length_cons,Nat.pow_succ]
    cases ray v u <;> simp <;> omega

theorem from_record (v w : Vec) (us : List Probe) (p : transcript v us=transcript w us) :
    ∀ t ∈ us, ray v t=ray w t := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [transcript,transcript] at p
    have h : ray v u=ray w u ∧ transcript v us=transcript w us := by
      revert p
      cases ray v u <;> cases ray w u <;> simp <;> omega
    intro t ht
    rcases List.mem_cons.mp ht with rfl|m
    · exact h.1
    exact ih h.2 t m

theorem strength {ts : List Probe} (h : ∀ v w, (∀ t ∈ ts,ray v t=ray w t) → v=w) :
    8 ≤ ts.length := by
  have b : 256 ≤ 2^ts.length := by
    apply Recall.cardinal (fun i => transcript (point i) ts) (fun _ _ => size ..)
    intro i hi j hj e
    have eq := h _ _ (from_record (point i) (point j) ts e)
    exact (written hi).symm.trans ((congrArg address eq).trans (written hj))
  apply Classical.byContradiction
  intro t
  have l := Nat.pow_le_pow_right (by decide : 0<2) (show ts.length≤7 by omega)
  omega

theorem eight {ts : List Probe} (p : scheme ts) (r : P) :
    8 ≤ (subset r ts).length := strength (extended p r)

end Xinghan.Marked.Listen
