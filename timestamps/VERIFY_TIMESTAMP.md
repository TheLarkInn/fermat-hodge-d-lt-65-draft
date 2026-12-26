# Independent RFC 3161 Priority Timestamp Verification

The complete frozen manuscript + Lean 4.36.0 bundle (`fermat_hodge_d_lt_65_complete_2026-12-26.tar.gz`, 22 files: `PAPER.pdf`, `PAPER.md`, `paper_hodge_fermat_d_lt_65.tex`, `SPECIALIST_REVIEW_DOSSIER.md`, and all 17 Lean 4.36.0 modules) has exact SHA-256 digest:

```
460e50dcd81cf1948a919cad5de3e03290bb216076c10b0796786466f4601b83
```

Two independent third-party RFC 3161 Time-Stamping Authorities signed this exact SHA-256 digest on **December 26, 2026**:

| Authority | Timestamp (UTC) | Proof File | Status |
|---|---|---|---|
| **FreeTSA** (`freetsa.org`) | `2026-12-26 23:26:59.908 GMT` | `hodge_complete_freetsa.tsr` | `Granted · Verification: OK` |
| **DigiCert Public TSA** (`timestamp.digicert.com`) | `2026-12-26 23:27:00 GMT` | `hodge_complete_digicert.tsr` | `Granted` |

## Verify Locally with OpenSSL

```bash
# Inspect FreeTSA timestamp token
openssl ts -reply -in timestamps/hodge_complete_freetsa.tsr -text

# Cryptographically verify FreeTSA signature against the query hash
openssl ts -verify \
  -in timestamps/hodge_complete_freetsa.tsr \
  -queryfile timestamps/hodge_complete_2026-12-26.tsq \
  -CAfile timestamps/freetsa_cacert.pem \
  -untrusted timestamps/freetsa_tsa.crt

# Inspect DigiCert timestamp token
openssl ts -reply -in timestamps/hodge_complete_digicert.tsr -text
```
