#ifndef CERT_SHA256_H
#define CERT_SHA256_H

#include <stddef.h>
#include <stdint.h>

typedef struct {
    uint32_t state[8];
    uint64_t bytes;
    unsigned char block[64];
} Sha256;

void sha_init(Sha256 *hash);
void sha_update(Sha256 *hash, const unsigned char *data, size_t length);
void sha_finish(Sha256 *hash, char hex[65]);

#endif
