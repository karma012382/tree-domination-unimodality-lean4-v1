import NatRing.Base
set_option genInjectivity false
set_option genCtorIdx false

namespace NatRing

abbrev sn (m n : Nat) : Int := Int.subNatNat m n

theorem sn_succ (m n : Nat) : sn (m+1) (n+1) = sn m n := by
  show Int.subNatNat (m+1) (n+1) = Int.subNatNat m n
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem sn_shift (k m n : Nat) : sn (k+m) (k+n) = sn m n := by
  induction k with
  | zero => rw [Nat.zero_add, Nat.zero_add]
  | succ k ih => rw [Nat.succ_add, Nat.succ_add, Nat.succ_eq_add_one, Nat.succ_eq_add_one, sn_succ, ih]

theorem sn_zero (m : Nat) : sn m 0 = Int.ofNat m := by
  show Int.subNatNat m 0 = _
  unfold Int.subNatNat
  rw [Nat.zero_sub]; rfl

theorem sn_pos (n k : Nat) : sn (n+k) n = Int.ofNat k := (sn_shift n k 0).trans (sn_zero k)

theorem sn_negv (m k : Nat) : sn m (m+(k+1)) = Int.negSucc k := sn_shift m 0 (k+1)

theorem sn_congr {m n p q : Nat} (h : m + q = p + n) : sn m n = sn p q := by
  rw [← sn_shift q m n, ← sn_shift n p q, Nat.add_comm q m, h, Nat.add_comm p n, Nat.add_comm q n]

theorem sn_rep (a : Int) : ∃ m n, a = sn m n := by
  cases a with
  | ofNat m => exact ⟨m, 0, (sn_zero m).symm⟩
  | negSucc n => exact ⟨0, n+1, rfl⟩

theorem nat_split (m n : Nat) : (∃ k, m = n + k) ∨ (∃ k, n = m + (k+1)) := by
  cases Nat.lt_or_ge m n with
  | inl h =>
    obtain ⟨k, hk⟩ := Nat.le.dest h
    exact Or.inr ⟨k, by rw [← hk, Nat.succ_add]; rfl⟩
  | inr h =>
    obtain ⟨k, hk⟩ := Nat.le.dest h
    exact Or.inl ⟨k, hk.symm⟩

theorem sn_add (a b c d : Nat) : sn a b + sn c d = sn (a+c) (b+d) := by
  cases nat_split a b with
  | inl h =>
    obtain ⟨k, rfl⟩ := h
    cases nat_split c d with
    | inl h' =>
      obtain ⟨l, rfl⟩ := h'
      rw [sn_pos, sn_pos, Nat.add_add_add_comm, sn_pos]; rfl
    | inr h' =>
      obtain ⟨l, rfl⟩ := h'
      rw [sn_pos, sn_negv]
      show sn k (l+1) = _
      apply sn_congr
      rw [Nat.add_left_comm k b, ← Nat.add_assoc k c, Nat.add_comm k c, Nat.add_assoc c k,
        Nat.add_assoc (b+k) c, Nat.add_assoc b k, Nat.add_left_comm k c]
  | inr h =>
    obtain ⟨k, rfl⟩ := h
    cases nat_split c d with
    | inl h' =>
      obtain ⟨l, rfl⟩ := h'
      rw [sn_negv, sn_pos]
      show sn l (k+1) = _
      apply sn_congr
      rw [Nat.add_assoc a, Nat.add_left_comm l a, Nat.add_assoc a, Nat.add_comm (k+1) d,
        ← Nat.add_assoc l d, Nat.add_comm l d]
    | inr h' =>
      obtain ⟨l, rfl⟩ := h'
      rw [sn_negv, sn_negv, Nat.add_add_add_comm]
      show Int.negSucc (k+l+1) = _
      have e : (k+1) + (l+1) = (k+l+1)+1 := by rw [Nat.add_add_add_comm]
      rw [e, sn_negv]

theorem neg_sn (a b : Nat) : -(sn a b) = sn b a := by
  cases nat_split a b with
  | inl h =>
    obtain ⟨k, rfl⟩ := h
    rw [sn_pos]
    cases k with
    | zero => exact (sn_pos b 0).symm
    | succ k => rw [sn_negv]; rfl
  | inr h => obtain ⟨k, rfl⟩ := h; rw [sn_negv, sn_pos]; rfl

theorem zadd_comm (a b : Int) : a + b = b + a := by
  obtain ⟨m, n, rfl⟩ := sn_rep a
  obtain ⟨p, q, rfl⟩ := sn_rep b
  rw [sn_add, sn_add, Nat.add_comm m, Nat.add_comm n]

theorem zadd_assoc (a b c : Int) : a + b + c = a + (b + c) := by
  obtain ⟨m, n, rfl⟩ := sn_rep a
  obtain ⟨p, q, rfl⟩ := sn_rep b
  obtain ⟨r, s, rfl⟩ := sn_rep c
  rw [sn_add, sn_add, sn_add, sn_add, Nat.add_assoc, Nat.add_assoc]

theorem zzero_add (a : Int) : 0 + a = a := by rw [zadd_comm, Int.add_zero]

theorem zneg_add (a : Int) : -a + a = 0 := by
  obtain ⟨m, n, rfl⟩ := sn_rep a
  rw [neg_sn, sn_add, Nat.add_comm n m]
  exact sn_pos (m+n) 0

theorem zsign (a : Int) : (∃ n : Nat, a = Int.ofNat n) ∨ (∃ n : Nat, a = -Int.ofNat (n+1)) := by
  cases a with
  | ofNat m => exact Or.inl ⟨m, rfl⟩
  | negSucc n => exact Or.inr ⟨n, rfl⟩

theorem zmul_comm (a b : Int) : a * b = b * a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact congrArg Int.ofNat (Nat.mul_comm m n)
    | negSucc n => exact congrArg Int.negOfNat (Nat.mul_comm m (n+1))
  | negSucc m =>
    cases b with
    | ofNat n => exact congrArg Int.negOfNat (Nat.mul_comm (m+1) n)
    | negSucc n => exact congrArg Int.ofNat (Nat.mul_comm (m+1) (n+1))

theorem negOfNat_eq (n : Nat) : Int.negOfNat n = -(Int.ofNat n) := by cases n <;> rfl

theorem zneg_mul (a b : Int) : -a * b = -(a * b) := by
  cases a with
  | ofNat m =>
    cases m with
    | zero =>
      cases b with
      | ofNat n =>
        show Int.ofNat (0 * n) = -(Int.ofNat (0 * n))
        rw [Nat.zero_mul]; rfl
      | negSucc n =>
        show Int.negOfNat (0 * (n+1)) = -(Int.negOfNat (0 * (n+1)))
        rw [Nat.zero_mul]; rfl
    | succ m =>
      cases b with
      | ofNat n => exact negOfNat_eq _
      | negSucc n =>
        show Int.ofNat ((m+1) * (n+1)) = -(Int.negOfNat ((m+1) * (n+1)))
        rw [negOfNat_eq, Int.neg_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      show Int.ofNat ((m+1) * n) = -(Int.negOfNat ((m+1) * n))
      rw [negOfNat_eq, Int.neg_neg]
    | negSucc n =>
      show Int.negOfNat ((m+1) * (n+1)) = -(Int.ofNat ((m+1) * (n+1)))
      exact negOfNat_eq _

theorem zmul_neg (a b : Int) : a * -b = -(a * b) := by
  rw [zmul_comm, zneg_mul, zmul_comm]

theorem zneg_add_distrib (a b : Int) : -(a + b) = -a + -b := by
  obtain ⟨m, n, rfl⟩ := sn_rep a
  obtain ⟨p, q, rfl⟩ := sn_rep b
  rw [sn_add, neg_sn, neg_sn, neg_sn, sn_add]

theorem zsucc_mul (m : Nat) (a : Int) : Int.ofNat (m+1) * a = Int.ofNat m * a + a := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (Nat.succ_mul m n)
  | negSucc n =>
    show Int.negOfNat ((m+1) * (n+1)) = Int.negOfNat (m * (n+1)) + Int.negSucc n
    rw [Nat.succ_mul]
    cases m * (n+1) with
    | zero => rw [Nat.zero_add]; rfl
    | succ k =>
      show Int.negSucc (k+1+n) = Int.negSucc (k+n+1)
      rw [Nat.add_right_comm]

theorem zofNat_mul_add (m : Nat) (a b : Int) :
    Int.ofNat m * (a + b) = Int.ofNat m * a + Int.ofNat m * b := by
  have h0 : ∀ x : Int, Int.ofNat 0 * x = 0 := by
    intro x
    cases x with
    | ofNat n => show Int.ofNat (0 * n) = 0; rw [Nat.zero_mul]; rfl
    | negSucc n => show Int.negOfNat (0 * (n+1)) = 0; rw [Nat.zero_mul]; rfl
  induction m with
  | zero => rw [h0, h0, h0]; rfl
  | succ m ih =>
    rw [zsucc_mul, zsucc_mul, zsucc_mul, ih, zadd_assoc, zadd_assoc]
    rw [← zadd_assoc (Int.ofNat m * b) a b, zadd_comm (Int.ofNat m * b) a, zadd_assoc a]

theorem zmul_add (a b c : Int) : a * (b + c) = a * b + a * c := by
  cases zsign a with
  | inl h => obtain ⟨m, rfl⟩ := h; exact zofNat_mul_add m b c
  | inr h =>
    obtain ⟨m, rfl⟩ := h
    rw [zneg_mul, zneg_mul, zneg_mul, zofNat_mul_add, zneg_add_distrib]

theorem zadd_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [zmul_comm, zmul_add, zmul_comm c a, zmul_comm c b]

theorem zmul_assoc (a b c : Int) : a * b * c = a * (b * c) := by
  have pos : ∀ (l m n : Nat), Int.ofNat l * Int.ofNat m * Int.ofNat n
      = Int.ofNat l * (Int.ofNat m * Int.ofNat n) :=
    fun l m n => congrArg Int.ofNat (nmul_assoc l m n)
  cases zsign a with
  | inl ha =>
    obtain ⟨l, rfl⟩ := ha
    cases zsign b with
    | inl hb =>
      obtain ⟨m, rfl⟩ := hb
      cases zsign c with
      | inl hc => obtain ⟨n, rfl⟩ := hc; exact pos l m n
      | inr hc => obtain ⟨n, rfl⟩ := hc; rw [zmul_neg, zmul_neg, zmul_neg, pos]
    | inr hb =>
      obtain ⟨m, rfl⟩ := hb
      cases zsign c with
      | inl hc => obtain ⟨n, rfl⟩ := hc; rw [zmul_neg, zneg_mul, zneg_mul, zmul_neg, pos]
      | inr hc =>
        obtain ⟨n, rfl⟩ := hc
        rw [zmul_neg, zmul_neg, zneg_mul, zneg_mul, zmul_neg, zmul_neg, zmul_neg, pos]
  | inr ha =>
    obtain ⟨l, rfl⟩ := ha
    rw [zneg_mul, zneg_mul, zneg_mul]
    cases zsign b with
    | inl hb =>
      obtain ⟨m, rfl⟩ := hb
      cases zsign c with
      | inl hc => obtain ⟨n, rfl⟩ := hc; rw [pos]
      | inr hc => obtain ⟨n, rfl⟩ := hc; rw [zmul_neg, zmul_neg, zmul_neg, pos]
    | inr hb =>
      obtain ⟨m, rfl⟩ := hb
      cases zsign c with
      | inl hc => obtain ⟨n, rfl⟩ := hc; rw [zmul_neg, zneg_mul, zneg_mul, zmul_neg, pos]
      | inr hc =>
        obtain ⟨n, rfl⟩ := hc
        rw [zmul_neg, zmul_neg, zneg_mul, zneg_mul, zmul_neg, zmul_neg, zmul_neg, pos]

theorem zone_mul (a : Int) : 1 * a = a := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (Nat.one_mul n)
  | negSucc n =>
    show Int.negOfNat (1 * (n+1)) = Int.negSucc n
    rw [Nat.one_mul]; rfl

class CRing (R : Type) [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n] : Prop where
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, a + b + c = a + (b + c)
  zero_add : ∀ a : R, 0 + a = a
  neg_add : ∀ a : R, -a + a = 0
  sub_eq : ∀ a b : R, a - b = a + -b
  mul_comm : ∀ a b : R, a * b = b * a
  mul_assoc : ∀ a b c : R, a * b * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  add_mul : ∀ a b c : R, (a + b) * c = a * c + b * c
  nat_succ : ∀ n : Nat, (OfNat.ofNat (n+1) : R) = OfNat.ofNat n + 1

instance : CRing Int where
  add_comm := zadd_comm
  add_assoc := zadd_assoc
  zero_add := zzero_add
  neg_add := zneg_add
  sub_eq := fun _ _ => rfl
  mul_comm := zmul_comm
  mul_assoc := zmul_assoc
  one_mul := zone_mul
  add_mul := zadd_mul
  nat_succ := fun _ => rfl

section
variable {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n] [CRing R]

theorem radd_zero (a : R) : a + 0 = a := by rw [CRing.add_comm, CRing.zero_add]

theorem radd_neg (a : R) : a + -a = 0 := by rw [CRing.add_comm, CRing.neg_add]

theorem radd_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← CRing.add_assoc, CRing.add_comm a b, CRing.add_assoc]

theorem radd_add_add_comm (a b c d : R) : a + b + (c + d) = a + c + (b + d) := by
  rw [CRing.add_assoc, radd_left_comm b c d, ← CRing.add_assoc]

theorem radd_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  rw [← CRing.zero_add b, ← CRing.neg_add a, CRing.add_assoc, h, ← CRing.add_assoc,
    CRing.neg_add, CRing.zero_add]

theorem rneg_unique {a b : R} (h : a + b = 0) : b = -a :=
  radd_left_cancel (h.trans (radd_neg a).symm)

theorem rneg_neg (a : R) : - -a = a := (rneg_unique (CRing.neg_add a)).symm

theorem rneg_zero : -(0 : R) = 0 := (rneg_unique (CRing.zero_add 0)).symm

theorem rneg_add (a b : R) : -(a + b) = -a + -b := by
  refine (rneg_unique ?_).symm
  rw [radd_add_add_comm, radd_neg, radd_neg, CRing.zero_add]

theorem rmul_add (a b c : R) : a * (b + c) = a * b + a * c := by
  rw [CRing.mul_comm, CRing.add_mul, CRing.mul_comm b, CRing.mul_comm c]

theorem rzero_mul (a : R) : 0 * a = 0 := by
  have h : (0 : R) * a + 0 * a = 0 * a + 0 := by
    rw [← CRing.add_mul, CRing.zero_add, radd_zero]
  exact radd_left_cancel h

theorem rmul_zero (a : R) : a * 0 = 0 := by rw [CRing.mul_comm, rzero_mul]

theorem rmul_one (a : R) : a * 1 = a := by rw [CRing.mul_comm, CRing.one_mul]

theorem rneg_mul (a b : R) : -a * b = -(a * b) := by
  refine rneg_unique ?_
  rw [← CRing.add_mul, radd_neg, rzero_mul]

theorem rmul_neg (a b : R) : a * -b = -(a * b) := by
  rw [CRing.mul_comm, rneg_mul, CRing.mul_comm]

theorem rmul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← CRing.mul_assoc, CRing.mul_comm a b, CRing.mul_assoc]

theorem rsub_self (a : R) : a - a = 0 := by rw [CRing.sub_eq, radd_neg]

theorem req_of_sub_zero {a b : R} (h : a - b = 0) : a = b := by
  rw [CRing.sub_eq] at h
  have h1 : -b + a = 0 := by rw [CRing.add_comm]; exact h
  exact (rneg_unique h1).trans (rneg_neg b)

abbrev nc (n : Nat) : R := OfNat.ofNat n

theorem nc_add (m n : Nat) : (nc (m + n) : R) = nc m + nc n := by
  induction n with
  | zero => exact (radd_zero _).symm
  | succ n ih =>
    show (nc (m + n + 1) : R) = nc m + nc (n + 1)
    have h1 : (nc (m + n + 1) : R) = nc (m + n) + 1 := CRing.nat_succ (m + n)
    have h2 : (nc (n + 1) : R) = nc n + 1 := CRing.nat_succ n
    rw [h1, h2, ih, CRing.add_assoc]

theorem nc_mul (m n : Nat) : (nc (m * n) : R) = nc m * nc n := by
  induction n with
  | zero => exact (rmul_zero _).symm
  | succ n ih =>
    have h2 : (nc (n + 1) : R) = nc n + 1 := CRing.nat_succ n
    show (nc (m * (n + 1)) : R) = nc m * nc (n + 1)
    rw [Nat.mul_succ, nc_add, ih, h2, rmul_add, rmul_one]

noncomputable def zc : Int → R
  | .ofNat n => nc n
  | .negSucc n => -(nc (n+1))

theorem zc_sn (m n : Nat) : (zc (sn m n) : R) = nc m + -(nc n) := by
  cases nat_split m n with
  | inl h =>
    obtain ⟨k, rfl⟩ := h
    rw [sn_pos, nc_add, CRing.add_comm (nc n), CRing.add_assoc, radd_neg, radd_zero]; rfl
  | inr h =>
    obtain ⟨k, rfl⟩ := h
    rw [sn_negv, nc_add, rneg_add, ← CRing.add_assoc, radd_neg, CRing.zero_add]; rfl

theorem zc_add (a b : Int) : (zc (a + b) : R) = zc a + zc b := by
  obtain ⟨m, n, rfl⟩ := sn_rep a
  obtain ⟨p, q, rfl⟩ := sn_rep b
  rw [sn_add, zc_sn, zc_sn, zc_sn, nc_add, nc_add, rneg_add, radd_add_add_comm]

theorem zc_neg (a : Int) : (zc (-a) : R) = -(zc a) := by
  obtain ⟨m, n, rfl⟩ := sn_rep a
  rw [neg_sn, zc_sn, zc_sn, rneg_add, rneg_neg, CRing.add_comm]

theorem zc_mul (a b : Int) : (zc (a * b) : R) = zc a * zc b := by
  have pos : ∀ m n : Nat, (zc (Int.ofNat m * Int.ofNat n) : R)
      = zc (Int.ofNat m) * zc (Int.ofNat n) := fun m n => nc_mul m n
  cases zsign a with
  | inl ha =>
    obtain ⟨m, rfl⟩ := ha
    cases zsign b with
    | inl hb => obtain ⟨n, rfl⟩ := hb; exact pos m n
    | inr hb => obtain ⟨n, rfl⟩ := hb; rw [zmul_neg, zc_neg, zc_neg, pos, rmul_neg]
  | inr ha =>
    obtain ⟨m, rfl⟩ := ha
    cases zsign b with
    | inl hb => obtain ⟨n, rfl⟩ := hb; rw [zneg_mul, zc_neg, zc_neg, pos, rneg_mul]
    | inr hb =>
      obtain ⟨n, rfl⟩ := hb
      rw [zneg_mul, zmul_neg, zc_neg, zc_neg, zc_neg, zc_neg, pos, rneg_mul, rmul_neg]

end

inductive Ex where
  | var (i : Nat)
  | num (k : Nat)
  | add (a b : Ex)
  | mul (a b : Ex)
  | neg (a : Ex)
  | sub (a b : Ex)

abbrev Mono := List Nat

abbrev Poly := List (Mono × Int)

noncomputable def cmpM : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: s, b :: t => if a = b then cmpM s t else if a < b then .lt else .gt

theorem cmpM_eq : ∀ (s t : Mono), cmpM s t = .eq → s = t
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: s, b :: t, h => by
    by_cases e : a = b
    · have h1 : cmpM (a :: s) (b :: t) = cmpM s t := ite_eq_left e
      rw [h1] at h
      rw [e, cmpM_eq s t h]
    · have h1 : cmpM (a :: s) (b :: t) = if a < b then .lt else .gt := ite_eq_right e
      rw [h1] at h
      by_cases l : a < b
      · rw [ite_eq_left l] at h; cases h
      · rw [ite_eq_right l] at h; cases h

noncomputable def insV (i : Nat) : Mono → Mono
  | [] => [i]
  | j :: s => if i ≤ j then i :: j :: s else j :: insV i s

noncomputable def mulM : Mono → Mono → Mono
  | [], t => t
  | i :: s, t => insV i (mulM s t)

noncomputable def addT (m : Mono) (c : Int) : Poly → Poly
  | [] => [(m, c)]
  | (m', c') :: p =>
    match cmpM m m' with
    | .lt => (m, c) :: (m', c') :: p
    | .eq => if c + c' = 0 then p else (m', c + c') :: p
    | .gt => (m', c') :: addT m c p

noncomputable def addP : Poly → Poly → Poly
  | [], q => q
  | (m, c) :: p, q => addT m c (addP p q)

noncomputable def mulT (m : Mono) (c : Int) : Poly → Poly
  | [] => []
  | (m', c') :: p => addT (mulM m m') (c * c') (mulT m c p)

noncomputable def mulP : Poly → Poly → Poly
  | [], _ => []
  | (m, c) :: p, q => addP (mulT m c q) (mulP p q)

noncomputable def negP : Poly → Poly
  | [] => []
  | (m, c) :: p => (m, -c) :: negP p

noncomputable def Ex.norm : Ex → Poly
  | .var i => [([i], 1)]
  | .num k => if k = 0 then [] else [([], Int.ofNat k)]
  | .add a b => addP a.norm b.norm
  | .mul a b => mulP a.norm b.norm
  | .neg a => negP a.norm
  | .sub a b => addP a.norm (negP b.norm)

noncomputable def Ex.same (a b : Ex) : Bool :=
  match (Ex.sub a b).norm with
  | [] => true
  | _ :: _ => false

section
variable {R : Type} [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n]

noncomputable def look : List R → Nat → R
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i+1 => look l i

noncomputable def Ex.eval (ρ : List R) : Ex → R
  | .var i => look ρ i
  | .num k => OfNat.ofNat k
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ
  | .neg a => -(a.eval ρ)
  | .sub a b => a.eval ρ - b.eval ρ

noncomputable def evM (ρ : List R) : Mono → R
  | [] => 1
  | i :: s => look ρ i * evM ρ s

noncomputable def evP (ρ : List R) : Poly → R
  | [] => 0
  | (m, c) :: p => zc c * evM ρ m + evP ρ p

variable [CRing R] (ρ : List R)

theorem evM_insV (i : Nat) (s : Mono) : evM ρ (insV i s) = look ρ i * evM ρ s := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    show evM ρ (if i ≤ j then i :: j :: s else j :: insV i s) = _
    by_cases h : i ≤ j
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
      show look ρ j * evM ρ (insV i s) = look ρ i * (look ρ j * evM ρ s)
      rw [ih, rmul_left_comm]

theorem evM_mulM (s t : Mono) : evM ρ (mulM s t) = evM ρ s * evM ρ t := by
  induction s with
  | nil => exact (CRing.one_mul _).symm
  | cons i s ih =>
    show evM ρ (insV i (mulM s t)) = look ρ i * evM ρ s * evM ρ t
    rw [evM_insV, ih, CRing.mul_assoc]

theorem evP_addT (m : Mono) (c : Int) (p : Poly) :
    evP ρ (addT m c p) = zc c * evM ρ m + evP ρ p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨m', c'⟩ := t
    show evP ρ (match cmpM m m' with
      | .lt => (m, c) :: (m', c') :: p
      | .eq => if c + c' = 0 then p else (m', c + c') :: p
      | .gt => (m', c') :: addT m c p) = zc c * evM ρ m + (zc c' * evM ρ m' + evP ρ p)
    cases h : cmpM m m' with
    | lt => rfl
    | eq =>
      have e := cmpM_eq m m' h
      show evP ρ (if c + c' = 0 then p else (m', c + c') :: p) = _
      rw [e, ← CRing.add_assoc, ← CRing.add_mul, ← zc_add]
      by_cases h0 : c + c' = 0
      · rw [ite_eq_left h0, h0]
        show _ = (0 : R) * _ + _
        rw [rzero_mul, CRing.zero_add]
      · rw [ite_eq_right h0]; rfl
    | gt =>
      show zc c' * evM ρ m' + evP ρ (addT m c p) = _
      rw [ih, radd_left_comm]

theorem evP_addP (p q : Poly) : evP ρ (addP p q) = evP ρ p + evP ρ q := by
  induction p with
  | nil => exact (CRing.zero_add _).symm
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    show evP ρ (addT m c (addP p q)) = zc c * evM ρ m + evP ρ p + evP ρ q
    rw [evP_addT, ih, CRing.add_assoc]

theorem evP_mulT (m : Mono) (c : Int) (p : Poly) :
    evP ρ (mulT m c p) = zc c * evM ρ m * evP ρ p := by
  induction p with
  | nil => exact (rmul_zero _).symm
  | cons t p ih =>
    obtain ⟨m', c'⟩ := t
    show evP ρ (addT (mulM m m') (c * c') (mulT m c p))
      = zc c * evM ρ m * (zc c' * evM ρ m' + evP ρ p)
    rw [evP_addT, ih, evM_mulM, zc_mul, rmul_add, CRing.mul_assoc, CRing.mul_assoc,
      CRing.mul_assoc, rmul_left_comm (zc c') (evM ρ m)]

theorem evP_mulP (p q : Poly) : evP ρ (mulP p q) = evP ρ p * evP ρ q := by
  induction p with
  | nil => exact (rzero_mul _).symm
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    show evP ρ (addP (mulT m c q) (mulP p q)) = (zc c * evM ρ m + evP ρ p) * evP ρ q
    rw [evP_addP, ih, evP_mulT, CRing.add_mul]

theorem evP_negP (p : Poly) : evP ρ (negP p) = -(evP ρ p) := by
  induction p with
  | nil => exact rneg_zero.symm
  | cons t p ih =>
    obtain ⟨m, c⟩ := t
    show zc (-c) * evM ρ m + evP ρ (negP p) = -(zc c * evM ρ m + evP ρ p)
    rw [ih, zc_neg, rneg_mul, rneg_add]

theorem Ex.norm_sound (e : Ex) : evP ρ e.norm = e.eval ρ := by
  induction e with
  | var i =>
    show zc 1 * (look ρ i * 1) + 0 = look ρ i
    have h : (zc 1 : R) = 1 := rfl
    rw [h, CRing.one_mul, rmul_one, radd_zero]
  | num k =>
    show evP ρ (if k = 0 then [] else [([], Int.ofNat k)]) = OfNat.ofNat k
    by_cases h : k = 0
    · rw [ite_eq_left h, h]; rfl
    · rw [ite_eq_right h]
      show (nc k : R) * 1 + 0 = _
      rw [rmul_one, radd_zero]
  | add a b iha ihb =>
    show evP ρ (addP a.norm b.norm) = a.eval ρ + b.eval ρ
    rw [evP_addP, iha, ihb]
  | mul a b iha ihb =>
    show evP ρ (mulP a.norm b.norm) = a.eval ρ * b.eval ρ
    rw [evP_mulP, iha, ihb]
  | neg a iha =>
    show evP ρ (negP a.norm) = -(a.eval ρ)
    rw [evP_negP, iha]
  | sub a b iha ihb =>
    show evP ρ (addP a.norm (negP b.norm)) = a.eval ρ - b.eval ρ
    rw [evP_addP, evP_negP, iha, ihb, CRing.sub_eq]

theorem Ex.same_sound {a b : Ex} (h : a.same b = true) : a.eval ρ = b.eval ρ := by
  have h1 : (Ex.sub a b).norm = [] := by
    unfold Ex.same at h
    cases hp : (Ex.sub a b).norm with
    | nil => rfl
    | cons t p => rw [hp] at h; cases h
  have h2 := Ex.norm_sound ρ (Ex.sub a b)
  rw [h1] at h2
  exact req_of_sub_zero h2.symm

end

section
variable {R : Type}

theorem app_assoc (a b c : List R) : a ++ b ++ c = a ++ (b ++ c) := by
  induction a with
  | nil => rfl
  | cons x a ih => exact congrArg (x :: ·) ih

theorem app_nil (a : List R) : a ++ [] = a := by
  induction a with
  | nil => rfl
  | cons x a ih => exact congrArg (x :: ·) ih

theorem ext_trans {ρ ρ1 ρ2 : List R} (h1 : ∃ t, ρ1 = ρ ++ t) (h2 : ∃ t, ρ2 = ρ1 ++ t) :
    ∃ t, ρ2 = ρ ++ t := by
  obtain ⟨s, rfl⟩ := h1
  obtain ⟨t, rfl⟩ := h2
  exact ⟨s ++ t, app_assoc _ _ _⟩

variable [Add R] [Mul R] [Neg R] [Sub R] [∀ n, OfNat R n]

class Idx (ρ : List R) (x : R) (i : outParam Nat) (ρ' : outParam (List R)) : Prop where
  ext : ∃ t, ρ' = ρ ++ t
  out : ∀ t, look (ρ' ++ t) i = x

instance idxNil (x : R) : Idx [] x 0 [x] := ⟨⟨[x], rfl⟩, fun _ => rfl⟩

instance (priority := low) idxThere (y x : R) (ρ ρ' : List R) (i : Nat) [h : Idx ρ x i ρ'] :
    Idx (y :: ρ) x (i+1) (y :: ρ') :=
  ⟨by obtain ⟨t, e⟩ := h.ext; exact ⟨t, congrArg (y :: ·) e⟩, fun t => h.out t⟩

instance idxHere (x : R) (ρ : List R) : Idx (x :: ρ) x 0 (x :: ρ) :=
  ⟨⟨[], (app_nil _).symm⟩, fun _ => rfl⟩

class Reify (ρ : List R) (x : R) (e : outParam Ex) (ρ' : outParam (List R)) : Prop where
  ext : ∃ t, ρ' = ρ ++ t
  out : ∀ t, e.eval (ρ' ++ t) = x

instance (priority := low) reifyAtom (ρ ρ' : List R) (x : R) (i : Nat) [h : Idx ρ x i ρ'] :
    Reify ρ x (.var i) ρ' := ⟨h.ext, h.out⟩

theorem out_mono {ρ1 ρ2 : List R} {x : R} {e : Ex} (h : ∀ t, e.eval (ρ1 ++ t) = x)
    (h2 : ∃ t, ρ2 = ρ1 ++ t) (t : List R) : e.eval (ρ2 ++ t) = x := by
  obtain ⟨s, rfl⟩ := h2
  rw [app_assoc]; exact h _

theorem reifyNum (ρ : List R) (k : Nat) : Reify ρ (OfNat.ofNat k : R) (.num k) ρ :=
  ⟨⟨[], (app_nil _).symm⟩, fun _ => rfl⟩

instance (ρ : List R) : Reify ρ (0 : R) (.num 0) ρ := reifyNum ρ 0
instance (ρ : List R) : Reify ρ (1 : R) (.num 1) ρ := reifyNum ρ 1
instance (ρ : List R) : Reify ρ (2 : R) (.num 2) ρ := reifyNum ρ 2
instance (ρ : List R) : Reify ρ (3 : R) (.num 3) ρ := reifyNum ρ 3
instance (ρ : List R) : Reify ρ (4 : R) (.num 4) ρ := reifyNum ρ 4

instance reifyAdd (ρ ρ1 ρ2 : List R) (x y : R) (a b : Ex) [h1 : Reify ρ x a ρ1]
    [h2 : Reify ρ1 y b ρ2] : Reify ρ (x + y) (.add a b) ρ2 :=
  ⟨ext_trans h1.ext h2.ext, fun t => by
    show a.eval _ + b.eval _ = _
    rw [out_mono h1.out h2.ext, h2.out]⟩

instance reifyMul (ρ ρ1 ρ2 : List R) (x y : R) (a b : Ex) [h1 : Reify ρ x a ρ1]
    [h2 : Reify ρ1 y b ρ2] : Reify ρ (x * y) (.mul a b) ρ2 :=
  ⟨ext_trans h1.ext h2.ext, fun t => by
    show a.eval _ * b.eval _ = _
    rw [out_mono h1.out h2.ext, h2.out]⟩

instance reifySub (ρ ρ1 ρ2 : List R) (x y : R) (a b : Ex) [h1 : Reify ρ x a ρ1]
    [h2 : Reify ρ1 y b ρ2] : Reify ρ (x - y) (.sub a b) ρ2 :=
  ⟨ext_trans h1.ext h2.ext, fun t => by
    show a.eval _ - b.eval _ = _
    rw [out_mono h1.out h2.ext, h2.out]⟩

instance reifyNeg (ρ ρ1 : List R) (x : R) (a : Ex) [h1 : Reify ρ x a ρ1] :
    Reify ρ (-x) (.neg a) ρ1 :=
  ⟨h1.ext, fun t => by show -(a.eval _) = _; rw [h1.out]⟩

theorem ring_solve [CRing R] {x y : R} {a b : Ex} {ρ1 ρ2 : List R} [h1 : Reify [] x a ρ1]
    [h2 : Reify ρ1 y b ρ2] (h : a.same b = true) : x = y := by
  have e1 := out_mono h1.out h2.ext []
  have e2 := h2.out []
  rw [← e1, ← e2]
  exact Ex.same_sound _ h

theorem eq_of_diff [CRing R] {a b c d : R} (h : c = d) (e : a - b = c - d) : a = b := by
  rw [h, rsub_self] at e
  exact req_of_sub_zero e

end

macro "ring" : tactic => `(tactic| exact ring_solve (by decide +kernel))

macro "lin_eq " h:term : tactic => `(tactic| exact eq_of_diff $h (by ring))

example (a b c : Int) : (a + b) * (a - b) + 2 * c = a * a - b * b + c + c := by ring
example (a b c d : Int) (h : a * b = c) : a * b * d + 1 = d * c + 1 := by lin_eq congrArg (· * d) h

end NatRing
