import FifteenOriginBridge

/-!
每条被三角形覆盖的边都迫使两端标记不同。若全图边都在三角形中，面积判据没有使局部标号条件更宽松。
-/
namespace Xinghan.Marked.Moving

open Exchange Compass DASMobius

variable {S : Type} {A : S → S → Prop} {i j : S}
variable {n : Nat} {w v : S → S → Bool} {b : Bool} {p : Fin n → S}

theorem corner_rule (c : S → Q) (i j k : S) :
    Compass.turn (apart c) i j k = true ↔ c i ≠ c j ∧ c j ≠ c k ∧ c k ≠ c i := by
  simp only [Compass.turn,apart_def]
  by_cases a : c i=c j
  · simp [a,ne_comm]
  by_cases b : c j=c k
  · simp [b,ne_comm]
  by_cases d : c k=c i
  · simp [d,ne_comm]
  simp [a,b,d]

theorem triangle (x y : S → Int) (i j k : S) :
    low (twiceArea (by decide : 0 < 3) (tri i j k) x y) = true ↔
    parityLabel x y i ≠ parityLabel x y j ∧ parityLabel x y j ≠ parityLabel x y k ∧
      parityLabel x y k ≠ parityLabel x y i := by
  rw [← corner_rule,← spin_inj (x := Compass.turn _ _ _ _),← tiny,← circuit_eq,parity_pair,shoelace,spin_inj]

def Share (A : S → S → Prop) (i j : S) :=
  A i j ∧ ∃ k, A j k ∧ A k i

theorem forced_good (x y : S → Int) (h : ParityArea A x y) :
    Paint (Share A) (parityLabel x y) := by
  rintro i j ⟨e,k,f,g⟩
  have a : Allowed A (by decide : 0 < 3) (tri i j k) := by
    intro v
    match v with
    | ⟨0,_⟩ => exact e
    | ⟨1,_⟩ => exact f
    | ⟨2,_⟩ => simpa [tri,Compass.step] using g
  exact ((triangle x y i j k).mp (h 3 _ _ a)).1

theorem covered (g : Loopless A) (t : ∀ i j, A i j → Share A i j) (x y : S → Int) :
    ParityArea A x y ↔ Paint A (parityLabel x y) := by
  classical
  constructor
  · intro h i j e; exact forced_good x y h i j (t i j e)
  intro h
  exact (convert g _ _).mp (solved (fixed_control g h))


def Joined (A : S → S → Prop) :=
  ∀ i j, A i j → Reach (Share A) (fun _ _ => false) i j

theorem same_part {f : S → Bool} (m : ∀ i j, Share A i j → f i=f j)
    (u : Reach (Share A) (fun _ _ => false) i j) : f i = f j := by
  obtain ⟨_,t⟩ := u
  induction t with
  | stay => rfl
  | next u e ih => exact ih.trans (m _ _ e)

theorem network (g : Loopless A) (u : BothWays A) (t : Joined A) (x y : S → Int) :
    ParityArea A x y ↔ Paint A (parityLabel x y) := by
  classical
  constructor
  · intro h
    obtain ⟨f,k⟩ := (fixed_area g u x y).mp h
    have m : ∀ i j, Share A i j → f i=f j := by
      intro a b z
      have ne : ¬(f a ^^ f b) = true := fun w =>
        forced_good x y h a b z ((k a b z.1).mp w)
      cases v : f a <;> cases w : f b <;> simp [v,w] at ne ⊢
    intro a b e aeq
    have bad := (k a b e).mpr aeq
    rw [same_part m (t _ _ e),Bool.xor_self] at bad
    contradiction
  intro h
  exact (convert g _ _).mp (solved (fixed_control g h))

theorem covered_joined (t : ∀ i j, A i j → Share A i j) : Joined A :=
  fun _ _ e => ⟨_,across (t _ _ e) _⟩

end Xinghan.Marked.Moving
