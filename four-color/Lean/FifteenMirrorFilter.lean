import FifteenMirrorPin

/-!
把虚线和所有代表一起看成观察窗。全钉住时，窗口读数等于各环指定起点通过与否的乘积。
-/
namespace Xinghan.Marked.Mirror

open Q
variable {E : Type} {B : List (List (E × E))} {A : List (E × E)}
variable {f g h : E → P} {i j k : P} {e m t : E} {M : List E}
variable {D : List (E × Mark)}
variable {s L : List E} {ρ : Row E} {b c d : E → P}

theorem mask_fail (a : ¬Agree c b L) (ρ : Row E) : inspect L b ρ c=0 :=
  Classical.byContradiction (fun h => a (inspect_nz L b ρ c h).2)

theorem on_same {k : E → P}
    (a : ∀ c, Agree c b L ↔ Agree c k M) (ρ : Row E) : inspect L b ρ=inspect M k ρ := by
  funext c
  by_cases e : Agree c b L
  · rw [inspect_at _ _ _ _ e,inspect_at _ _ _ _ ((a _).mp e)]
  rw [mask_fail e,mask_fail (fun h => e ((a c).mpr h))]

theorem filter_cons (e : E) (L : List E) (b : E → P) (ρ : Row E) (c : E → P) :
    inspect (e::L) b ρ c=if c e=b e then inspect L b ρ c else 0 := by
  by_cases u : Agree c b L
  · rw [inspect,inspect_at _ _ _ _ u,inspect_at _ _ _ _ u]
  rw [inspect,mask_fail u,mask_fail u]
  split <;> rfl

def signal (D : List (E × Mark)) (b : E → P) : Q :=
  if D.all (fun p => Bin p.2 (b p.1) (b p.1)) then 1 else 0

theorem sign_in (t : accept D b) : signal D b=1 := by
  unfold signal
  rw [ite_eq_left (List.all_eq_true.mpr (fun p h => as_path.mpr (t p h)))]

theorem sign_out (t : ¬accept D b) : signal D b=0 := by
  unfold signal
  rw [ite_eq_right (fun z => t (fun p h => as_path.mp (List.all_eq_true.mp z p h)))]

variable [DecidableEq E]

theorem rows_cover (B : List (List (E × E))) :
    ∀ x∈chairs B++wires B, x∈names (web B) :=
  fun _ u => (reg ..).mpr ((List.mem_append.mp u).imp_left (fun h => chairs_in B h))

theorem pinned (w : Layout B) (b : E → P) :
    read (names (web B)) (inspect (chairs B++wires B) b (test (web B))) bare=
      signal (tickets b B) b := by
  by_cases t : accept (tickets b B) b
  · obtain ⟨g,a,h⟩ := (exact_pins w).mp t
    have z : ∀ c, Agree c b (chairs B++wires B) ↔ Agree c g (chairs B++wires B) :=
      fun c => ⟨fun u x p => (u x p).trans (a x p).symm,fun u x p => (u x p).trans (a x p)⟩
    rw [on_same z,pin_read (rows_cover B) (pinning B) h,sign_in t]
  have z : inspect (chairs B++wires B) b (test (web B))=fun _ => 0 := by
    funext c
    apply Classical.byContradiction
    intro u
    obtain ⟨a,h⟩ := inspect_nz _ _ _ _ u
    exact t ((exact_pins w).mpr ⟨c,h,(test_live ..).2 a⟩)
  rw [z,read_zero,sign_out t]

omit [DecidableEq E] in
theorem records_eq (a : Agree f g (wires B)) : tickets f B=tickets g B := by
  induction B with
  | nil => rfl
  | cons A B ih =>
    have e := ih (fun x h => a _ (List.mem_append_right _ h))
    have v := same_rim (show Agree f g (pins A) from fun x h => a _ (List.mem_append_left _ h))
    cases A with
    | nil => exact e
    | cons p A => obtain ⟨x,y⟩ := p; rw [tickets,tickets,e,v]

end Xinghan.Marked.Mirror
